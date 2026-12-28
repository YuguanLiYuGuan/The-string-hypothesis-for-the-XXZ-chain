import XXZ.PhaseFourDetAway

/-! A diagonal specialization of the divided-difference element has
scalar value det J on its own joint eigenline. Thus only critical
solutions can need a nonvanishing argument. At such a solution the
matrix attached to a character has square zero. -/
noncomputable section
open Polynomial Matrix Complex Finset
namespace XXZ.Step65.Det
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison Arithmetic
variable {n : ℕ} {α : ℂ} {p : Projection n} {χ v : Word n → ℂ}
    {w : Index n → ℂ}

theorem EvalAt.diagonal (h : ∀ j, EvalAt α v (fun q => q.w j) (w j)) :
    EvalAt α v (Det.fixed α w) (J (cosh α) w).det := by
  rw [← difference_diagonal]
  apply EvalAt.det (L:=fun q => (1/2:ℂ) •
    (WeightedMap.jacobianAt (coordinate (cosh q.η)) q.w +
      WeightedMap.jacobianAt (coordinate (cosh α)) w)) (K:=difference (cosh α) w w)
  intro i j
  exact (EvalAt.const _).mul ((EvalAt.entry h i j).add (EvalAt.const _))

namespace Expansion
variable (e : Expansion n α)

theorem eigen (h : Character p α χ) (i : Word n) :
    p.member α i * e.slice p χ α = χ i • e.slice p χ α := by
  rw [←e.image,←Projection.realize_mult,mulVec_mulVec,e.balanced,←mulVec_mulVec,
    h.products,mulVec_smul,map_smul]

theorem square (h : Character p α χ)
    (he : ∀ i, p.member α i *ᵥ v = χ i • v)
    (hw : ∀ j, EvalAt α v (fun q => q.w j) (w j)) (hv : v ≠ 0) :
    e.slice p χ α ^ 2 = (J (cosh α) w).det • e.slice p χ α := by
  have ha := e.action he hw hv
  have eq := (ha.eval he).eq (EvalAt.diagonal hw) hv
  have hb : (∑ i, p.coefficient α (e.slice p χ α) i • p.member α i) =
      e.slice p χ α := ha.in_basis p
  rw [sq,←eq]
  conv_lhs => lhs;rw [←hb]
  simp only [Matrix.sum_mul,Matrix.smul_mul,e.eigen h,smul_smul,dotProduct,sum_smul]

end Expansion

/-- Only the critical joint characters need to be tested. -/
def Critical (n : ℕ) (α : ℂ) :=
  ∀ (v : Word n → ℂ) (w : Index n → ℂ), v ≠ 0 →
    (∀ j, EvalAt α v (fun q => q.w j) (w j)) → site n (cosh α) w = X^(2*n) →
    (J (cosh α) w).det = 0 →
    ∀ M, AtCenter α (fixed α w) M → M α ^ 2 = 0 → M α ≠ 0

theorem Pivots.matches_critical (h : Pivots n α) (hc : Critical n α) :
    (poly n).rootMultiplicity (2*cosh α) =
      (polyC (xxzPoly n)).rootMultiplicity (2*cosh α) := by
  obtain ⟨e⟩ := h.expansion
  let p := Projection.actual n
  apply e.matches_of_characters p h
  intro χ hχ hz
  obtain ⟨v,w,hv,he,hw,hs⟩ := hχ.solution h
  have hm := e.action he hw hv
  have h0 : e.slice p χ α = 0 := by rw [←e.image,hz,map_zero]
  have hd : (J (cosh α) w).det = 0 :=
    (EvalAt.diagonal hw).eq ⟨_,hm,by rw [h0,zero_mulVec,zero_smul]⟩ hv
  exact hc v w hv hw hs hd _ hm (by rw [e.square hχ he hw hv,hd,zero_smul]) h0

theorem factorization_of_critical (n : ℕ)
    (hi : ∀ m ∈ Icc 2 n, ∀ d ∈ Angle.numerators m, AtInterior n m d)
    (he : AtPositive n)
    (hu : ∀ α, Pivots n α → Critical n α) :
    ∃ c : ℂ, c ≠ 0 ∧ poly n = C c * Angle.corrected n := by
  apply factorization_of_branches n hi he
  · intro x hl hr hx
    obtain ⟨α,ha,hp⟩ := pivots_interior hl hr hx
    have hg : (poly n).rootMultiplicity (x:ℂ) = 0 := by
      rw [ha,hp.matches_critical (hu α hp),←ha]
      exact rootMultiplicity_eq_zero (show ¬(polyC (xxzPoly n)).IsRoot (x:ℂ) from Near.center_ne n x)
    exact fun hz => (rootMultiplicity_pos (poly_nonzero n) |>.mpr hz).ne' hg
  intro x hx
  obtain ⟨α,ha,rfl⟩ := Pivots.nonreal hx
  have hp := Pivots.positive_re n ha
  exact hp.matches_critical (hu α hp)

end XXZ.Step65.Det
