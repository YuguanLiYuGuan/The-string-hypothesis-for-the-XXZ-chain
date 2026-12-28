import StringsIX.CenterResult

/-! A first coefficient of a strictly contracting power still tends
to zero, including a factor depending analytically on the angle. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Matrix Finset Product
set_option maxHeartbeats 1800000


open Bond Filter WithLp AnnalsGibbs.Inversion Q.Generic
open scoped Topology Matrix.Norms.L2Operator
variable {c : Model} {b z Δ B C γ δ : ℝ} {r a : Bool}
  {Z : ℝ → ℕ → ℂ}
  {ν gL gR : ℝ} {φ : ℕ → ℝ} {periodic : Bool}
  {m : ℕ → ℕ}
  [∀ L, Nonempty (Sector L (m L))]
  {E : ∀ L, Sector L (m L) → ℝ}
  {V : ∀ L, Inversion.Reorder.Fusion.Selection.Frame L (m L)}

open Prob


open Complex

def head₁ (c : Model) (κ : ℂ) :=
  (c.withLength (fun _ => 0) 0).h (κ,-κ) 1 / c.capRoot κ

theorem head₁_analytic (c : Model) : AnalyticAt ℂ c.head₁ 0 :=
  ((c.withLength (fun _ => 0) 0).a_minus 1).div c.a_capRoot
    (by rw [capRoot_zero]; exact c.cap_ne)

theorem head_one (c : Model) (κ : ℂ) : c.h (κ,-κ) 1 =
    (c.withLength (fun _ => 0) 0).h (κ,-κ) 1 * sinh (c.u (κ,-κ) 1) ^ c.degree := by
  cases e : c.per <;> simp only [Model.h,withLength,degree,e,Bool.false_eq_true,ite_false,ite_true,Nat.mul_zero,pow_zero,mul_one] <;> rfl

theorem falling {x : ℂ} (hx : ‖x‖ < 1) :
    Tendsto (fun n : ℕ => (n:ℂ) * x^(n-1)) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1,tendsto_zero_iff_norm_tendsto_zero]
  have h₁ := tendsto_pow_const_mul_const_pow_of_lt_one 1 (norm_nonneg x) hx
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg x) hx
  have h := h₁.add h₂
  rw [zero_add] at h
  refine h.congr fun n => ?_
  rw [norm_mul,Complex.norm_natCast,norm_pow,Nat.add_sub_cancel,
    Nat.cast_add,Nat.cast_one,pow_one,add_mul,one_mul]

theorem deriv_contract (A B : ℂ → ℂ) (ha : AnalyticAt ℂ A 0)
    (hb : AnalyticAt ℂ B 0) (hB : ‖B 0‖ < 1) :
    Tendsto (fun n : ℕ => deriv (fun κ => A κ * B κ^n) 0) atTop (𝓝 0) := by
  have h₁ := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hB).const_mul (deriv A 0)
  have h₂ := ((falling hB).mul_const (deriv B 0)).const_mul (A 0)
  have h := h₁.add h₂
  simp only [mul_zero,zero_mul,add_zero] at h
  exact h.congr fun n => (ha.differentiableAt.hasDerivAt.mul
    (hb.differentiableAt.hasDerivAt.pow n)).deriv.symm

theorem degree_tends (c : Model) (m : ℕ → ℕ) :
    Tendsto (fun L => (c.withLength m L).degree) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro L
  change L ≤ _
  cases hp : c.per <;> simp [degree,withLength,hp] <;> omega

theorem unit_factor (c : Model) : ‖c.omega⁻¹‖ = 1 := by
  cases e : c.per <;> simp [omega,e]

#print axioms head_one
#print axioms deriv_contract
#print axioms degree_tends
end XXZ.StringsIX.Resonance.Model
end
