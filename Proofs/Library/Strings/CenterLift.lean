import StringsIX.CenterCauchy

/-! Derive a diagonal mean estimate for the lower transfer matrix
from a bound on a circle, in the same (fixed) physical sector. -/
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


open Metric

theorem derivative_diagonal (c : Model) (W : c.Basis) (i : c.Site)
    (A : ℂ → c.Mat) (h : ∀ j k, DifferentiableAt ℂ (fun x => A x j k) 0) :
    HasDerivAt (fun x => c.element W i (A x)) (c.element W i (derivM A)) 0 := by
  change HasDerivAt (fun x => star (W i).ofLp ⬝ᵥ A x *ᵥ (W i).ofLp)
    (star (W i).ofLp ⬝ᵥ (derivM A) *ᵥ (W i).ofLp) 0
  exact HasDerivAt.fun_sum fun j _ => (HasDerivAt.fun_sum fun k _ =>
    ((h j k).hasDerivAt.mul_const ((W i).ofLp k))).const_mul _

theorem bound_cut (c : Model) (W : c.Basis) (w : c.Site → ℝ) (hw : ∀ i, 0 ≤ w i)
    {R A : ℝ} (hr : 0 < R)
    (hd : ∀ i, DifferentiableOn ℂ (fun x => c.element W i (c.cutC x)) (closedBall 0 R))
    (h : ∀ x ∈ sphere (0:ℂ) R, ∑ i, w i * ‖c.element W i (c.cutC x)‖ ≤ A) :
    ∑ i, w i * ‖c.element W i (derivM c.cutC)‖ ≤ A / R := by
  have hh := mean_cauchy w hw (fun i x => c.element W i (c.cutC x)) hr hd h
  have he (i : c.Site) := (c.derivative_diagonal W i c.cutC
    (fun j k => (c.a_cutC j k).differentiableAt)).deriv
  simpa only [he] using hh

def cutTest (c : Model) (m : ℕ → ℕ)
    (V : ∀ L, Reorder.Fusion.Selection.Frame L (m L))
    (p : Weights (fun L => Sector L (m L))) : Prop :=
  ∃ R A : ℕ → ℝ, Tendsto (fun L => A L / R L / (L:ℝ)) atTop (𝓝 0) ∧
    ∀ᶠ L in atTop, let u := c.withLength m L; 0 < R L ∧ (∀ i, DifferentiableOn ℂ (fun x => u.element (V L) i (u.cutC x))
        (closedBall 0 (R L))) ∧
      ∀ x ∈ sphere (0:ℂ) (R L), ∑ i, p.p L i * ‖u.element (V L) i (u.cutC x)‖ ≤ A L

theorem cutTest.neglect {p : Weights (fun L => Sector L (m L))}
    (h : c.cutTest m V p) : Negligible p (c.cutValue m V) := by
  obtain ⟨R,A,h₁,h₂⟩ := h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ ?_ ?_
  · exact Eventually.of_forall fun L => div_nonneg
      (sum_nonneg fun i _ => mul_nonneg (p.pos _ _) (norm_nonneg _)) (Nat.cast_nonneg _)
  filter_upwards [h₂] with L he
  exact div_le_div_of_nonneg_right
    ((c.withLength m L).bound_cut (V L) (p.p L) (p.pos L) he.1 he.2.1 he.2.2)
    (Nat.cast_nonneg _)

#print axioms derivative_diagonal
#print axioms bound_cut
#print axioms cutTest.neglect
end XXZ.StringsIX.Resonance.Model
end
