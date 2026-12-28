import StringsIX.CenterRatio
import StringsIX.CenterPower

/-! At s=2 there is no residual estimate to assume on the lower
transfer matrix. Both the scalar phase and the sector may vary with L. -/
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

def scalar₂ (c : Model) (κ : ℂ) := c.head₁ κ * c.quotient₁ κ ^ c.degree

theorem matrix₂ (c : Model) (hs : c.s = 2) :
    ∀ᶠ κ in 𝓝 (0:ℂ), c.cutC κ = (c.omega⁻¹ * c.scalar₂ κ) • (1:c.Mat) := by
  filter_upwards [c.leading_factor] with κ hκ
  rw [c.cutC_two hs,hκ,c.head_one,scalar₂,quotient₁,head₁,div_pow]
  congr 1
  simp only [mul_inv,div_eq_mul_inv]
  ring

theorem deriv₂ (c : Model) (hs : c.s = 2) :
    derivM c.cutC = (c.omega⁻¹ * deriv c.scalar₂ 0) • (1:c.Mat) := by
  have ha : DifferentiableAt ℂ c.scalar₂ 0 :=
    c.head₁_analytic.differentiableAt.mul (c.quotient₁_analytic.differentiableAt.pow _)
  ext i j
  have e : (fun κ => c.cutC κ i j) =ᶠ[𝓝 (0:ℂ)] (fun κ =>
      c.omega⁻¹ * c.scalar₂ κ * (1:c.Mat) i j) :=
    (c.matrix₂ hs).mono fun _ h => congrArg (fun A => A i j) h
  exact e.deriv_eq.trans
    (((ha.hasDerivAt.const_mul c.omega⁻¹).mul_const ((1:c.Mat) i j)).deriv)

theorem entry₂ (c : Model) (hs : c.s = 2) (W : c.Basis) (i : c.Site) :
    c.element W i (derivM c.cutC) = c.omega⁻¹ * deriv c.scalar₂ 0 := by
  rw [c.deriv₂ hs,map_smul,element_one,smul_eq_mul,mul_one]

theorem neglect₂ (hs : c.s = 2) (ht : c.t = Real.pi / 2)
    (hw : |c.w.im - Real.pi| < Real.pi / 2)
    (p : Weights (fun L => Sector L (m L))) :
    Negligible p (c.cutValue m V) := by
  have h := ((deriv_contract c.head₁ c.quotient₁ c.head₁_analytic c.quotient₁_analytic
    (core_two ht hw)).comp (c.degree_tends m)).norm
  rw [norm_zero] at h
  let y := fun L => (c.withLength m L).omega⁻¹ * deriv (c.withLength m L).scalar₂ 0
  have hy : Tendsto (fun L => ‖y L‖) atTop (𝓝 0) := by
    refine h.congr fun L => ?_
    dsimp only [y,Function.comp_apply]
    rw [norm_mul,unit_factor,one_mul]
    rfl
  refine (Negligible.size p (x:=y) (hy.div_atTop tendsto_natCast_atTop_atTop)).congr ?_
  filter_upwards with L i
  exact ((c.withLength m L).entry₂ hs (V L) i).symm

#print axioms matrix₂
#print axioms deriv₂
#print axioms neglect₂
end XXZ.StringsIX.Resonance.Model
end
