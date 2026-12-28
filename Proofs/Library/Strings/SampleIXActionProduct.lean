import StringsIX.AxisAction

/-! The fused eigenvalues are determined by the second-order recurrence
with denominators lower. These denominators do not vanish off the
imaginary axis. Thus pointwise convergence of transfer eigenvalues
suffices, without any regularity of Q at the intermediate samples. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open Set Filter Complex
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Inversion.Reorder.Fusion
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000

variable (c : Model)

variable {p : ℕ → ℝ}

theorem tendsto_b_B (hp : Tendsto p atTop (𝓝 c.b)) (z : ℂ) :
    Tendsto (fun n => ({c with b := p n} : Model).B 0 z) atTop (𝓝 (c.B 0 z)) := by
  have h : Continuous (fun x : ℝ => Q.ends sinh cosh (c.eta 0) x c.d z) := by
    unfold Q.ends Q.boundary
    exact (continuous_const.sub (((continuous_const.mul Complex.continuous_ofReal).mul
      continuous_const).div_const _)).mul continuous_const
  exact (h.tendsto c.b).comp hp

theorem tendsto_b_R (hp : Tendsto p atTop (𝓝 c.b)) (j : ℕ) :
    Tendsto (fun n => ({c with b := p n} : Model).R 0 j) atTop (𝓝 (c.R 0 j)) := by
  unfold R
  exact tendsto_finsetProd _ fun k _ =>
    (c.tendsto_b_B hp (c.u 0 k)).div (c.tendsto_b_B hp (-c.u 0 k)) (c.B_neg_ne k)

theorem tendsto_b_twist (hp : Tendsto p atTop (𝓝 c.b)) :
    Tendsto (fun n => Q.twist (p n)) atTop (𝓝 (Q.twist c.b)) := by
  have h : Continuous Q.twist := Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)
  exact (h.tendsto c.b).comp hp

theorem tendsto_b_h (hp : Tendsto p atTop (𝓝 c.b)) (j : ℕ) :
    Tendsto (fun n => ({c with b := p n} : Model).h 0 j) atTop (𝓝 (c.h 0 j)) := by
  let H (x : ℝ) := if c.per then (Q.twist x ^ j)⁻¹ * sinh (c.u 0 j)^c.L
    else (({c with b := x} : Model).R 0 j * sinh (2*c.u 0 j) /
      ({c with b := x} : Model).B 0 (-c.u 0 j)) * sinh (c.u 0 j)^(2*c.L)
  change Tendsto (fun n => H (p n)) atTop (𝓝 (H c.b))
  by_cases he : c.per
  · simp only [H,ite_eq_left he]
    exact (((c.tendsto_b_twist hp).pow j).inv₀
      (pow_ne_zero _ (exp_ne_zero _))).mul tendsto_const_nhds
  simp only [H,ite_eq_right he]
  exact (((c.tendsto_b_R hp j).mul tendsto_const_nhds).div
    (c.tendsto_b_B hp (-c.u 0 j)) (c.B_neg_ne j)).mul tendsto_const_nhds

theorem tendsto_b_upper (hp : Tendsto p atTop (𝓝 c.b)) (j : ℕ) :
    Tendsto (fun n => ({c with b := p n} : Model).upper 0 j) atTop (𝓝 (c.upper 0 j)) := by
  let U (x : ℝ) := if c.per then sinh (c.u 0 (j+1))^c.L
    else sinh (2*c.u 0 (j+1)) * ({c with b := x} : Model).B 0 (c.u 0 j) *
      sinh (c.u 0 (j+1))^(2*c.L) / sinh (2*c.u 0 j + c.eta 0)
  change Tendsto (fun n => U (p n)) atTop (𝓝 (U c.b))
  by_cases he : c.per
  · simp only [U,ite_eq_left he]; exact tendsto_const_nhds
  simp only [U,ite_eq_right he]
  exact ((tendsto_const_nhds.mul (c.tendsto_b_B hp (c.u 0 j))).mul
    tendsto_const_nhds).div_const _

theorem tendsto_b_lower (hp : Tendsto p atTop (𝓝 c.b)) (j : ℕ) :
    Tendsto (fun n => ({c with b := p n} : Model).lower 0 j) atTop (𝓝 (c.lower 0 j)) := by
  let D (x : ℝ) := if c.per then Q.twist x * sinh (c.u 0 j)^c.L
    else sinh (2*c.u 0 j) * ({c with b := x} : Model).B 0 (-c.u 0 (j+1)) *
      sinh (c.u 0 j)^(2*c.L) / sinh (2*c.u 0 j + c.eta 0)
  change Tendsto (fun n => D (p n)) atTop (𝓝 (D c.b))
  by_cases he : c.per
  · simp only [D,ite_eq_left he]
    exact (c.tendsto_b_twist hp).mul tendsto_const_nhds
  simp only [D,ite_eq_right he]
  exact ((tendsto_const_nhds.mul (c.tendsto_b_B hp (-c.u 0 (j+1)))).mul
    tendsto_const_nhds).div_const _

variable {τ : ℕ → ℂ → ℂ} {g : ℂ → ℂ}

theorem spec_at_zero (f : ℂ → ℂ) (i m : ℕ) :
    c.spec c.t f 0 i m = value (c.h 0) (f ∘ (c.ends c.t).u (c.x 0))
      (c.upper 0) (c.lower 0) i m := by
  have h := c.spec_value c.t f 0 i m
  rw [c.atW0] at h
  exact h.symm

theorem tendsto_b_spec (hp : Tendsto p atTop (𝓝 c.b))
    (hτ : ∀ u, Tendsto (fun n => τ n u) atTop (𝓝 (g u))) (i m : ℕ) :
    Tendsto (fun n => ({c with b := p n} : Model).spec c.t (τ n) 0 i m)
      atTop (𝓝 (c.spec c.t g 0 i m)) := by
  simp only [spec_at_zero]
  induction m using Nat.twoStepInduction with
  | zero => simp only [value_zero]; exact tendsto_const_nhds
  | one => simp only [value_one]; exact c.tendsto_b_h hp i
  | more m ih ih' =>
    simp only [value_step,Function.comp_apply]
    exact (((hτ ((c.ends c.t).u (c.x 0) (i+m))).mul ih').sub
      ((c.tendsto_b_upper hp (i+m)).mul ih)).div (c.tendsto_b_lower hp (i+m)) (c.lower_ne _)

theorem tendsto_b_product (hp : Tendsto p atTop (𝓝 c.b))
    (hτ : ∀ u, Tendsto (fun n => τ n u) atTop (𝓝 (g u))) :
    Tendsto (fun n => ({c with b := p n} : Model).product (τ n)) atTop (𝓝 (c.product g)) := by
  simp only [product_spec]
  exact ((c.tendsto_b_spec hp hτ 0 c.s).mul (c.tendsto_b_spec hp hτ 1 c.s)).div
    ((c.tendsto_b_h hp 0).mul (c.tendsto_b_h hp c.s)) (mul_ne_zero (c.h_ne 0) (c.h_ne c.s))

#print axioms XXZ.StringsIX.Resonance.Model.tendsto_b_B
#print axioms XXZ.StringsIX.Resonance.Model.tendsto_b_R
#print axioms XXZ.StringsIX.Resonance.Model.tendsto_b_twist
#print axioms XXZ.StringsIX.Resonance.Model.tendsto_b_h
#print axioms XXZ.StringsIX.Resonance.Model.tendsto_b_upper
#print axioms XXZ.StringsIX.Resonance.Model.tendsto_b_lower
#print axioms XXZ.StringsIX.Resonance.Model.spec_at_zero
#print axioms XXZ.StringsIX.Resonance.Model.tendsto_b_spec
#print axioms XXZ.StringsIX.Resonance.Model.tendsto_b_product
end XXZ.StringsIX.Resonance.Model
end
