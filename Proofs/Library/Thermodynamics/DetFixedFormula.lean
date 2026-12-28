import XXZ.PhaseFourDetFixedReduced
import XXZ.PhaseFourDetFixedRecover

/-! Step68_jacobian (3). Combine the two Vandermonde factors with
the exact shift product (4), then recover f,H from the quotient. -/
noncomputable section
open Polynomial Matrix Finset
namespace XXZ.Step68.Shift
open Step61.Chart Step61.Auxiliary Step65.Orbits.Nodes Step65.Orbits.Rational
variable {a : Shape} {v h : Fin a.M → ℂ} {Γ : ℂ[X]}

theorem both_positive {q : ℕ} {v : Fin q → ℂ} {η : ℂ} (hr : Regular η Γ v) :
    0 < both η v Γ := by
  exact prod_pos fun i _ => norm_pos_iff.mpr (mul_ne_zero (hr.values i _) (hr.values i _))

theorem gap_positive {q : ℕ} {v : Fin q → ℂ} {η : ℂ} (hr : Regular η Γ v) :
    0 < gap η v := by
  refine prod_pos fun i _ => norm_pos_iff.mpr (sub_ne_zero.mpr ?_)
  intro h
  have ht : (i,true)=(i,false) := hr.shifts h
  cases ht

theorem shift_exact (hE : a.EAt Γ (coords v h)=0) :
    ‖(vandermonde (values a.η v ∘ enum a.M)).det‖ * inside v (lower h) * boundary a.η v =
    gap a.η v * ‖(vandermonde (base ∘ v)).det‖^2 * Real.sqrt (both a.η v Γ) := by
  have hb : 0 ≤ boundary a.η v := by unfold boundary; positivity
  have hi : 0 ≤ inside v (lower h) := by unfold inside; positivity
  have hg : 0 ≤ gap a.η v := by unfold gap; positivity
  have hc : 0 ≤ both a.η v Γ := by unfold both; positivity
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  have he := selected_cancellation (enum a.M) v 1 (T:=lower h) (coord_equal hE)
  rw [show tail a.η v 1=1 by simp [tail],mul_one] at he
  rw [he,mul_pow (gap a.η v * _),Real.sq_sqrt hc]

theorem cancel {D G I V R A C : ℝ} (hc : 0 < C) (hi : I ≠ 0) (hr : R ≠ 0)
    (he : C⁻¹*V*D=G*I⁻¹) (hs : V*I*A=R*Real.sqrt C) :
    D=G*Real.sqrt C*A/R := by
  have hh : V*I*D=G*C := by
    field_simp at he
    linear_combination he
  apply (eq_div_iff hr).mpr
  apply mul_right_cancel₀ (Real.sqrt_pos.mpr hc).ne'
  calc
    D*R*Real.sqrt C = V*I*D*A := by rw [mul_assoc,←hs]; ring
    _ = G*Real.sqrt C*A*Real.sqrt C := by rw [hh];linear_combination -G*A*Real.sq_sqrt hc.le

theorem residual_formula (hr : Regular a.η Γ v) (hE : a.EAt Γ (coords v h)=0) :
    ‖(dE a Γ v h).toLinearMap.det‖ =
      ‖(G a.η Γ v).det‖ * Real.sqrt (both a.η v Γ) * boundary a.η v /
        (gap a.η v * ‖(vandermonde (base ∘ v)).det‖^2) := by
  have hi : inside v (lower h) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun i _ => norm_ne_zero_iff.mpr (regular_h hr hE i))
  have hn := norm_ne_zero_iff.mpr (det_vandermonde_ne_zero_iff.mpr hr.roots)
  exact cancel (both_positive hr) hi (mul_ne_zero (gap_positive hr).ne' (pow_ne_zero _ hn))
    (before_shift hr hE) (shift_exact hE)

theorem full_formula (hr : Regular a.η Γ v) (hE : a.EAt Γ (coords v h)=0)
    {x : Step61.Limit.Point a.n} (hx : a.pr x=coords v h) (he : lower (a.Φ x)+X^(2*a.n)=Γ) :
    ‖(a.dΦ x).toLinearMap.det‖ =
      a.factor^(2*a.k) * (‖(G a.η Γ v).det‖ * Real.sqrt (both a.η v Γ) * boundary a.η v /
        (gap a.η v * ‖(vandermonde (base ∘ v)).det‖^2)) := by
  rw [a.determinant_at x he,←residual_formula hr hE,Shape.dAt,hx]
  rfl

theorem homogeneous_formula (hr : Regular a.η (X^(2*a.n)) v)
    (hE : a.EAt (X^(2*a.n)) (coords v h)=0)
    {x : Step61.Limit.Point a.n} (hx : a.pr x=coords v h) (he : a.Φ x=0) :
    ‖(a.dΦ x).toLinearMap.det‖ =
      a.factor^(2*a.k) * (‖(G a.η (X^(2*a.n)) v).det‖ * center a.η v^(2*a.n) * boundary a.η v /
        (gap a.η v * ‖(vandermonde (base ∘ v)).det‖^2)) := by
  have h₁ : lower (a.Φ x)+X^(2*a.n)=X^(2*a.n) := by
    rw [he]
    ext j
    simp [lower_coeff]
  have hc : 0 ≤ center a.η v := by unfold center;positivity
  rw [full_formula hr hE hx h₁,both_homogeneous,Real.sqrt_sq (pow_nonneg hc _)]

theorem exists_formula (hr : Regular a.η Γ v) (hE : a.EAt Γ (coords v h)=0)
    (hΓ : Γ.IsMonicOfDegree (2*a.n)) :
    ∃! x, (a.pr x=coords v h ∧ lower (a.Φ x)+X^(2*a.n)=Γ) ∧
      ‖(a.dΦ x).toLinearMap.det‖ =
        a.factor^(2*a.k) * (‖(G a.η Γ v).det‖ * Real.sqrt (both a.η v Γ) * boundary a.η v /
          (gap a.η v * ‖(vandermonde (base ∘ v)).det‖^2)) := by
  obtain ⟨x,hx,hu⟩ := a.unique_lift hΓ hE
  exact ⟨x,⟨hx,full_formula hr hE hx.1 hx.2⟩,fun y hy => hu y hy.1⟩

end XXZ.Step68.Shift
