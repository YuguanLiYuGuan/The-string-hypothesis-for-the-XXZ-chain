import XXZ.ArithmeticResultant
import Mathlib.NumberTheory.MahlerMeasure
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable

/-! Large multiplicity factors in §5 of the arithmetic notes.

All roots below use X = 2Δ. Mathlib's bounded-degree finiteness theorem for
the Mahler measure bounds the possible monic factors once the leading
coefficient and the common bound for the roots are available. -/

noncomputable section
open Polynomial
namespace XXZ.Arithmetic

/-- A root of a monic irreducible integer polynomial with no real conjugate. -/
def integralNonreal (z : ℂ) : Prop :=
  ∃ f : ℤ[X], f.Monic ∧ Irreducible f ∧ z ∈ (polyC f).roots ∧
    ∀ w ∈ (polyC f).roots, w.im ≠ 0

private theorem irreducible_at_root (z : ℂ) (P : ℤ[X]) (hp : P ≠ 0)
    (hz : (polyC P).eval z = 0) :
    ∃ f : ℤ[X], Irreducible f ∧ (polyC f).eval z = 0 := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit u hu =>
    have h := (hu.map ((evalRingHom z).comp (mapRingHom (Int.castRingHom ℂ)))).ne_zero
    exact (h hz).elim
  | mul a i ha hi ih =>
    rw [polyC, Polynomial.map_mul, eval_mul] at hz
    rcases mul_eq_zero.mp hz with h|h
    · exact ⟨i, hi, h⟩
    · exact ih ha h

private theorem cast_twice (P : ℤ[X]) :
    (P.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ) = polyC P := by
  rw [map_map, polyC]
  congr 1

private theorem irred_power_dvd {z : ℂ} {f : ℤ[X]} (hi : Irreducible f)
    (hz : (polyC f).eval z = 0) (k : ℕ) (P : ℤ[X]) (hp : P ≠ 0)
    (hk : k ≤ (polyC P).rootMultiplicity z) : f ^ k ∣ P := by
  have hpr : f.IsPrimitive := hi.isPrimitive (by
    rw [← card_roots_polyC]
    exact ne_of_gt (Multiset.card_pos_iff_exists_mem.mpr
      ⟨z,(mem_roots (polyC_ne_zero hi.ne_zero)).mpr hz⟩))
  have hiq := (hpr.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hi
  have hsep : (polyC f).Separable := by
    rw [← cast_twice]
    exact hiq.separable.map
  have hv := rootMultiplicity_le_one_of_separable hsep z
  have hroot : (f.map (algebraMap ℤ ℚ)).aeval z = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, cast_twice, hz]
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    have hz' := (rootMultiplicity_pos (x := z) (polyC_ne_zero hp)).mp (Nat.zero_lt_of_lt hk)
    have hd : f ∣ P := by
      apply hpr.dvd_of_fraction_map_dvd_fraction_map (K := ℚ)
      apply (hiq.dvd_iff_aeval_eq_zero hroot).mp
      rw [aeval_def, eval₂_eq_eval_map, cast_twice]
      exact hz'
    obtain ⟨Q,rfl⟩ := hd
    have hq := right_ne_zero_of_mul hp
    have hfc : polyC (f * Q) = polyC f * polyC Q := Polynomial.map_mul _
    rw [hfc, rootMultiplicity_mul (hfc ▸ polyC_ne_zero hp)] at hk
    rw [pow_succ']
    exact mul_dvd_mul_left f (ih Q hq (by omega))

private theorem unit_leadingCoeff_of_power_dvd {f P : ℤ[X]} (hf' : f ≠ 0) (hp : P ≠ 0) (k : ℕ) (hf : f ^ k ∣ P)
    (hl : Real.log ‖(polyC P).leadingCoeff‖ < k * Real.log 2) :
    f.leadingCoeff = 1 ∨ f.leadingCoeff = -1 := by
  have ha := leadingCoeff_dvd_leadingCoeff hf
  rw [leadingCoeff_pow] at ha
  have hb := Int.le_of_dvd (abs_pos.mpr (leadingCoeff_ne_zero.mpr hp))
      (show |f.leadingCoeff ^ k| ∣ |P.leadingCoeff| by simpa only [abs_dvd, dvd_abs] using ha)
  rw [abs_pow] at hb
  by_contra! he
  have hc : (2 : ℤ) ≤ |f.leadingCoeff| := by
    have := leadingCoeff_ne_zero.mpr hf'
    rw [abs_eq_max_neg]
    omega
  have hd : (2 : ℤ)^k ≤ |P.leadingCoeff| := le_trans (by gcongr) hb
  rw [polyC, leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int,
      show (Int.castRingHom ℂ) P.leadingCoeff = (P.leadingCoeff : ℂ) from rfl,
      Complex.norm_intCast, ← Real.log_pow] at hl
  exact (Real.log_le_log (by positivity : (0 : ℝ) < 2^k) (by exact_mod_cast hd)).not_gt hl


private theorem finite_monic_roots (R : ℝ) (n : ℕ) :
    {z : ℂ | ∃ f : ℤ[X], f.Monic ∧ f.natDegree ≤ n ∧ z ∈ (polyC f).roots ∧
      ∀ w ∈ (polyC f).roots, ‖w‖ ≤ R}.Finite := by
  let B := max 1 R
  have hB : 1 ≤ B := le_max_left _ _
  let C : NNReal := ⟨B^n, pow_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans hB) _⟩
  apply (Set.Finite.biUnion (t := fun f : ℤ[X] => {z | z ∈ (polyC f).roots})
    (finite_mahlerMeasure_le n C) (fun f _ => Multiset.finite_toSet _)).subset
  rintro z ⟨f,hm,hd,hz,hR⟩
  apply Set.mem_biUnion (x := f)
  · refine ⟨hd,?_⟩
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, (hm.map _).leadingCoeff,
      norm_one, one_mul]
    change ((polyC f).roots.map (fun w => max 1 ‖w‖)).prod ≤ B ^ n
    refine le_trans ?_ (pow_le_pow_right₀ hB hd)
    rw [← card_roots_polyC, ← Multiset.prod_replicate, ← Multiset.map_const']
    apply Multiset.prod_map_le_prod_map₀
    · intro w _
      exact (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
    · intro w hw
      exact max_le hB ((hR w hw).trans (le_max_right _ _))
  · exact hz

private theorem factor_normalized {f P : ℤ[X]} {z : ℂ} (hi : Irreducible f)
    (hz : (polyC f).eval z = 0) (hu : f.leadingCoeff = 1 ∨ f.leadingCoeff = -1)
    (hd : f ∣ P) : ∃ q : ℤ[X], q.Monic ∧ Irreducible q ∧ q ∣ P ∧
    q.natDegree = f.natDegree ∧ z ∈ (polyC q).roots := by
  rcases hu with h|h
  · exact ⟨f,h,hi,hd,rfl,(mem_roots (polyC_ne_zero hi.ne_zero)).mpr hz⟩
  · have hq : Irreducible (-f) := Associated.irreducible ⟨-1, mul_neg_one f⟩ hi
    refine ⟨-f,?_,hq,neg_dvd.mpr hd,natDegree_neg _,?_⟩
    · rw [Monic, leadingCoeff_neg, h, neg_neg]
    · rw [mem_roots (polyC_ne_zero hq.ne_zero), IsRoot.def, polyC, Polynomial.map_neg, eval_neg]
      exact neg_eq_zero.mpr hz


/-- Roots contributing at least ε of the total degree come from finitely many
monic irreducibles, uniformly in the degree. The strict height hypothesis
holds eventually when log of the leading coefficient is o(degree). -/
theorem finite_heavy_roots (R ε : ℝ) (he : 0 < ε) :
    ∃ S : Set ℂ, S.Finite ∧ (∀ z ∈ S, integralNonreal z) ∧ ∀ P : ℤ[X], P ≠ 0 →
    (∀ w ∈ (polyC P).roots, ‖w‖ ≤ R) → (∀ w ∈ (polyC P).roots, w.im ≠ 0) →
    Real.log ‖(polyC P).leadingCoeff‖ < ε * P.natDegree * Real.log 2 →
    ∀ z ∈ (polyC P).roots, ε * P.natDegree ≤ ((polyC P).rootMultiplicity z : ℝ) → z ∈ S := by
  let n := ⌈1 / ε⌉₊
  refine ⟨_, (finite_monic_roots R n).inter_of_left {z | integralNonreal z},
    fun z hz => hz.2, ?_⟩
  intro P hp hb hr hl z hz hge
  let k := (polyC P).rootMultiplicity z
  have hroot := (mem_roots (polyC_ne_zero hp)).mp hz
  have hk : 0 < k := (rootMultiplicity_pos (polyC_ne_zero hp)).mpr hroot
  obtain ⟨f,hi,hf⟩ := irreducible_at_root z P hp hroot
  have hdiv := irred_power_dvd hi hf k P hp le_rfl
  have hlog := unit_leadingCoeff_of_power_dvd hi.ne_zero hp k hdiv
    (hl.trans_le (mul_le_mul_of_nonneg_right hge (Real.log_nonneg (by norm_num))))
  have hdeg : f.natDegree ≤ n := by
    have hd := natDegree_le_of_dvd hdiv hp
    rw [natDegree_pow] at hd
    have h₁ : (k : ℝ) * f.natDegree ≤ P.natDegree := by exact_mod_cast hd
    have h₂ : (P.natDegree : ℝ) ≤ (k : ℝ) / ε :=
      (le_div_iff₀' he).mpr hge
    have h₃ : (f.natDegree : ℝ) ≤ 1 / ε := by
      apply le_of_mul_le_mul_left _ (by exact_mod_cast hk : (0 : ℝ) < k)
      simpa only [← mul_div_assoc, mul_one] using h₁.trans h₂
    exact_mod_cast h₃.trans (Nat.le_ceil (1 / ε))
  obtain ⟨q,hqm,hqi,hqd,hqn,hqz⟩ :=
    factor_normalized hi hf hlog ((dvd_pow_self _ hk.ne').trans hdiv)
  have hle : (polyC q).roots ≤ (polyC P).roots :=
    roots.le_of_dvd (polyC_ne_zero hp) (Polynomial.map_dvd (Int.castRingHom ℂ) hqd)
  exact ⟨⟨q,hqm,hqn.le.trans hdeg,hqz,fun w hw => hb w (Multiset.mem_of_le hle hw)⟩,
    ⟨q,hqm,hqi,hqz,fun w hw => hr w (Multiset.mem_of_le hle hw)⟩⟩

end XXZ.Arithmetic

