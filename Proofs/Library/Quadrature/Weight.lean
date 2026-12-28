import Mathlib
import XXZ.Step22Physical
import XXZ.Step22Trace

/-! The weighted count uses the stabilized kernel at each energy. -/
noncomputable section
open Module LinearMap
namespace XXZ.Step33
open Step22

section
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def multiplicity (A : Module.End ℂ V) (e : ℂ) : ℕ :=
  finrank ℂ (ker (shift A e ^ finrank ℂ V))

def weight (A : Module.End ℂ V) (e : ℂ) : ℕ :=
  multiplicity A e - finrank ℂ (ker (shift A e))

theorem count_le_weight (A : Module.End ℂ V) (e : ℂ) : atEnergy A e ≤ weight A e :=
  Nat.sub_le_sub_right (Submodule.finrank_mono ((shift A e).ker_pow_le_ker_pow_finrank 2)) _

theorem weight_pos_iff (A : Module.End ℂ V) (e : ℂ) :
    0 < weight A e ↔ HasJordanChain A e := by
  rw [← atEnergy_pos_iff]
  refine ⟨fun hw => ?_, fun h => h.trans_le (count_le_weight A e)⟩
  let f := shift A e
  by_contra hn
  have le : finrank ℂ (ker (f ^ 2)) ≤ finrank ℂ (ker f) := Nat.le_of_sub_eq_zero
    (Nat.eq_zero_of_not_pos hn)
  have eq : ker (f ^ 1) = ker (f ^ (1+1)) := by
    rw [pow_one]
    exact Submodule.eq_of_le_of_finrank_le (ker_le_ker_square f) le
  have stab := Module.End.ker_pow_constant eq (finrank ℂ V)
  rw [pow_one, Module.End.ker_pow_eq_ker_pow_finrank_of_le (by omega :
    finrank ℂ V ≤ 1 + finrank ℂ V)] at stab
  change 0 < finrank ℂ (ker (f ^ finrank ℂ V)) - finrank ℂ (ker f) at hw
  rw [← stab, Nat.sub_self] at hw
  exact Nat.lt_irrefl _ hw
end

abbrev op (n : ℕ) := openLinear (2*n) n

def weightedAt (n : ℕ) (z : ℂ) : ℕ :=
  ∑ e ∈ energies (op n z), weight (op n z) e

def weightedTotal (n : ℕ) : ℕ :=
  ∑ z ∈ allHalfFillingEP n, weightedAt n z

theorem blockCount_le (n : ℕ) (z : ℂ) : blockCount n z ≤ weightedAt n z :=
  Finset.sum_le_sum fun e _ => count_le_weight (op n z) e

theorem weightedAt_pos_iff (n : ℕ) (z : ℂ) :
    0 < weightedAt n z ↔ IsPhysicalEP (2*n) n z := by
  refine ⟨fun hp => ?_, fun h => ((blockCount_pos_iff n z).mpr h).trans_le (blockCount_le n z)⟩
  by_contra h
  have hz : weightedAt n z = 0 := Finset.sum_eq_zero fun e _ =>
    Nat.eq_zero_of_not_pos fun he => h ⟨e,(weight_pos_iff _ _).mp he⟩
  omega

/-- Any finite set of parameters can be used in a lower bound, including
points whose contribution turns out to vanish. -/
theorem sum_le_total (n : ℕ) (s : Finset ℂ) :
    ∑ z ∈ s, weightedAt n z ≤ weightedTotal n := by
  let u := s ∪ allHalfFillingEP n
  calc
    _ ≤ ∑ z ∈ u, weightedAt n z :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => Nat.zero_le _)
    _ = weightedTotal n := (Finset.sum_subset Finset.subset_union_right fun z _ hz =>
      Nat.eq_zero_of_not_pos fun hp =>
        hz ((mem_allHalfFillingEP n z).mpr ((weightedAt_pos_iff n z).mp hp))).symm

/-- Factor the constant matrix through the range of its linear operator. -/
theorem nullity_le_order {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℂ → Matrix ι ι ℂ} {a : ℂ}
    (hm : ∀ i j, AnalyticAt ℂ (fun z => M z i j) a)
    (f : Module.End ℂ (ι → ℂ)) (hf : M a = toMatrix' f) :
    (finrank ℂ (ker f) : ℕ∞) ≤ analyticOrderAt (fun z => (M z).det) a := by
  let b := (Module.finBasis ℂ (range f)).equivFun
  let x := (range f).subtype.comp b.symm.toLinearMap
  let y := b.toLinearMap.comp f.rangeRestrict
  have hxy : M a = toMatrix' x * toMatrix' y := by
    rw [hf, ← toMatrix'_comp]
    congr 1
    apply LinearMap.ext
    intro v
    simp [x,y]
  have hd := f.finrank_range_add_finrank_ker
  simp only [Module.finrank_fintype_fun_eq_card] at hd
  have h := order_ge_card_sub_of_factor hm _ _ hxy
  rw [Fintype.card_fin, ← hd, Nat.add_sub_cancel_left] at h
  exact h

/-- Use the sign H - E I. The constant affine energy shift in openLinear
only translates the test slope. -/
def line (n : ℕ) (a e c z : ℂ) :=
  toMatrix' (shift (op n z) (e + c * (z-a)))

theorem line_analytic (n : ℕ) (a e c : ℂ) (i j : Sector (2*n) n) :
    AnalyticAt ℂ (fun z => line n a e c z i j) a := by
  change AnalyticAt ℂ (fun z => openXXZ z (Pi.single j 1) i -
    (e + c * (z-a)) * (Pi.single j 1 : Sector (2*n) n → ℂ) i) a
  conv in openXXZ _ _ _ => rw [openXXZ_affine]
  exact (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).sub
    ((analyticAt_const.add (analyticAt_const.mul
      (analyticAt_id.sub analyticAt_const))).mul analyticAt_const)

theorem line_nullity_le (n : ℕ) (a e c : ℂ) :
    (finrank ℂ (ker (shift (op n a) e)) : ℕ∞) ≤
      analyticOrderAt (fun z => (line n a e c z).det) a :=
  nullity_le_order (line_analytic n a e c) (shift (op n a) e) (by simp [line])

end XXZ.Step33


