import StringsIX.CenterResult

/-! Scalar remainder at s = 2. The free-fermion strip is open;
a pointwise strict inequality suffices for the length limit. -/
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
open scoped ComplexConjugate

theorem twice_norm_sq (x : ℂ) :
    2*‖sinh x‖^2 = Real.cosh (2*x.re) - Real.cos (2*x.im) := by
  have h₁ : ((2*x.re:ℝ):ℂ) = x + conj x := by apply Complex.ext <;> simp <;> ring
  have h₂ : ((2*x.im:ℝ):ℂ) * I = x - conj x := by apply Complex.ext <;> simp <;> ring
  apply Complex.ofReal_injective
  rw [ofReal_sub,ofReal_cosh,ofReal_cos,h₁,←cosh_mul_I,h₂,cosh_add,cosh_sub,
    sinh_conj,ofReal_mul,ofReal_ofNat,ofReal_pow,←Complex.mul_conj']
  ring

def quotient₁ (c : Model) (κ : ℂ) := sinh (c.u (κ,-κ) 1) / c.scale κ

theorem core_two (ht : c.t = Real.pi / 2) (hw : |c.w.im - Real.pi| < Real.pi / 2) :
    ‖c.quotient₁ 0‖ < 1 := by
  have h : Real.cos c.w.im < 0 := by
    have hp := Real.cos_pos_of_mem_Ioo (show c.w.im - Real.pi ∈ Set.Ioo (-(Real.pi/2))
        (Real.pi/2) from abs_lt.mp hw)
    rw [Real.cos_sub,Real.sin_pi,Real.cos_pi] at hp
    linarith
  have hs := twice_norm_sq (c.w/2)
  have hy := twice_norm_sq (c.u (0,-0) 1)
  rw [show (c.u (0,-0) 1).re = (c.w/2).re by simp [u,eta],
    show 2*(c.u (0,-0) 1).im = c.w.im + Real.pi by simp [u,eta,ht];ring,
    Real.cos_add_pi] at hy
  rw [show 2*(c.w/2).im = c.w.im by simp;ring] at hs
  rw [quotient₁,scale_zero,norm_div,div_lt_one (norm_pos_iff.mpr c.bulk_ne)]
  nlinarith [norm_nonneg (sinh (c.w/2)),norm_nonneg (sinh (c.u (0,-0) 1))]

theorem quotient₁_analytic (c : Model) : AnalyticAt ℂ c.quotient₁ 0 := by
  have hi : AnalyticAt ℂ (fun z : ℂ => sinh (c.u (z,-z) 1)) 0 := by
    unfold u eta
    fun_prop
  exact hi.div c.a_scale (by rw [c.scale_zero]; exact c.bulk_ne)

#print axioms twice_norm_sq
#print axioms core_two
#print axioms quotient₁_analytic
end XXZ.StringsIX.Resonance.Model
end
