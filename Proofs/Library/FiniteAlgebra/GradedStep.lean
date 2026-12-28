import XXZ.PhaseThreeGraded

/-! The Hilbert series after division by one homogeneous non-zero-divisor. -/
noncomputable section
open MvPolynomial Module Submodule
namespace XXZ.Step37.WeightedMap.Graded
variable {σ : Type}
local notation "A" => MvPolynomial σ ℂ

def proj {I J : Ideal (A)} (h : I ≤ J) := (Ideal.Quotient.factorₐ ℂ h).toLinearMap

theorem map_pieceAt {I J : Ideal (A)} (h : I ≤ J) (w : σ → ℕ) (m : ℕ) :
    (pieceAt w I m).map (proj h) = pieceAt w J m := by
  ext y
  rw [Submodule.mem_map,pieceAt_mem]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨p,hp,rfl⟩ := pieceAt_mem.mp hx
    exact ⟨p,hp,rfl⟩
  rintro ⟨p,hp,rfl⟩
  exact ⟨_,pieceAt_mem.mpr ⟨p,hp,rfl⟩,rfl⟩

def projAdd (I : Ideal (A)) (q : A) :=
  proj (show I ≤ I ⊔ Ideal.span {q} from le_sup_left)

theorem projAdd_zero {I : Ideal (A)} {p q : A} :
    projAdd I q (Ideal.Quotient.mk I p) = 0 ↔ p ∈ I ⊔ Ideal.span {q} :=
  Ideal.Quotient.eq_zero_iff_mem

theorem ker_eq {I : Ideal (A)} {w : σ → ℕ} {q : A} {n : ℕ}
    (hi : Closed w I) (hq : IsWeightedHomogeneous w q n) (m : ℕ) :
    pieceAt w I m ⊓ LinearMap.ker (projAdd I q) =
    if n ≤ m then (pieceAt w I (m-n)).map
      (LinearMap.mul ℂ ((A) ⧸ I) (Ideal.Quotient.mk I q)) else ⊥ := by
  ext y
  rw [mem_inf,LinearMap.mem_ker,pieceAt_mem]
  split
  next h =>
    rw [mem_map]
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,h'⟩
      have hh := decompose hi hq (projAdd_zero.mp h') m
      rw [if_pos h,hp.weightedHomogeneousComponent_same] at hh
      obtain ⟨a,ha,hb⟩ := hh
      refine ⟨Ideal.Quotient.mk I a,pieceAt_mem.mpr ⟨a,ha,rfl⟩,?_⟩
      change Ideal.Quotient.mk I q * Ideal.Quotient.mk I a = _
      rw [← map_mul,eq_comm,Ideal.Quotient.eq]
      exact hb
    rintro ⟨x,hx,rfl⟩
    obtain ⟨a,ha,rfl⟩ := pieceAt_mem.mp hx
    change (_ ∧ projAdd I q (Ideal.Quotient.mk I q * Ideal.Quotient.mk I a) = 0)
    rw [← map_mul,projAdd_zero]
    exact ⟨⟨q*a,by simpa only [Nat.add_sub_of_le h] using hq.mul ha,rfl⟩,
      (show Ideal.span {q} ≤ I ⊔ Ideal.span {q} from le_sup_right)
        (Ideal.mem_span_singleton.mpr ⟨a,rfl⟩)⟩
  next h =>
    rw [Submodule.mem_bot]
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,h'⟩
      have hh := decompose hi hq (projAdd_zero.mp h') m
      rw [if_neg h,hp.weightedHomogeneousComponent_same] at hh
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hh
    rintro rfl
    exact ⟨⟨0,isWeightedHomogeneous_zero ..,map_zero _⟩,map_zero _⟩

theorem next_series [Fintype σ] {I : Ideal (A)} {w : σ → ℕ} {q : A} {n : ℕ}
    (hw : ∀ i, 0 < w i) (hi : Closed w I) (hq : IsWeightedHomogeneous w q n)
    (hr : IsSMulRegular ((A) ⧸ I) q) :
    series w (I ⊔ Ideal.span {q}) =
      (1-PowerSeries.X^n) * series w I := by
  ext m
  rw [sub_mul,one_mul, map_sub,PowerSeries.coeff_X_pow_mul']
  simp only [series,PowerSeries.coeff_mk]
  have hfin := pieceAt_finite hw I m
  have he := image_formula (pieceAt w I m) (projAdd I q)
  rw [ker_eq hi hq,projAdd,map_pieceAt] at he
  by_cases h : n ≤ m
  · let f := LinearMap.mul ℂ ((A) ⧸ I) (Ideal.Quotient.mk I q)
    have hf : Function.Injective f := hr
    have he' := (equivMapOfInjective f hf (pieceAt w I (m-n))).finrank_eq
    rw [if_pos h,← he'] at he
    rw [if_pos h];omega
  rw [if_neg h,finrank_bot,add_zero] at he
  rw [if_neg h,sub_zero,he]

end XXZ.Step37.WeightedMap.Graded
