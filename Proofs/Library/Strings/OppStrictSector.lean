import StringsIX.OppStrictSmall

/-! Transfer the two-pass differentiated estimate to fixed-particle
thermal weights. The diagonal functional in Model.tiny uses only the
sector, the operator and the frame, hence is independent of c. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.General
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Matrix Finset Product
set_option maxHeartbeats 1600000
open Gibbs.Bond Filter WithLp AnnalsGibbs.Inversion Q.Generic
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace
variable {c : Model} {b z Δ B C : ℝ}
  {ν gL gR : ℝ} {φ : ℕ → ℝ} {periodic : Bool}
  {m : ℕ → ℕ}
  [∀ L, Nonempty (Sector L (m L))]
  {E : ∀ L, Sector L (m L) → ℝ}
  {V : ∀ L, Inversion.Reorder.Fusion.Selection.Frame L (m L)}

open Prob Inversion.Reorder Inversion.Reorder.Fusion Inversion.Reorder.Fusion.Selection
open Spin.MetricForm Spin.MetricForm.Line Model
variable {f : Ends.Values m} {q : ∀ L, Coeff L (m L)}
variable {M : ℕ} {phaseBit : Bool} {t x y : ℝ}


theorem bounded_sublinear {A : Product.State} (h : ∀ n, ‖A n‖ ≤ B) : sublinear b z Δ A := by
  intro s _
  refine ⟨fun _ => 0,0,0,?_,?_⟩
  · simp only [sub_zero]
    exact squeeze_zero (fun n => by positivity)
      (fun n => div_le_div_of_nonneg_right (h n) (by positivity))
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards with n
  simp [weighted,square]

theorem insertion_tiny (c : Model)
    (hu : uniformBulk b z Δ)
    (ha : PassNorm.Admissible (M+1) phaseBit t y) (hx : x ≠ 0)
    (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
    (he : ∀ᶠ L in atTop, ∀ i,
      reduced Δ gL gR (φ L) periodic L *ᵥ ofLp (liftVector (spinBasis (V L) i)) =
        (E L i:ℂ) • ofLp (liftVector (spinBasis (V L) i)))
    (w : Terms (M+1) (M+1) → ℂ → ℂ) (α : Terms (M+1) (M+1)) :
    let v := point (M+1) phaseBit t x y
    let η := anisotropy t
    let d := strictMean ha x b Δ z
    c.tiny V (Boundary.thermal b E) (fun n =>
      insertion n η v (Spin.scalar (M+1) η v) d w α) := by
  intro v η d
  let A := passZero (M+1) η v true (leftI α) (leftJ α)
  let Y := passZero (M+1) η v false (rightI α) (rightJ α)
  obtain ⟨K,_,hb⟩ := admissible_pair ha hx
  have hA : ∀ n, ‖A n‖ ≤ K := fun n => hb n _ _ _
  have hY : ∀ n, ‖Y n‖ ≤ K := fun n => hb n _ _ _
  have hAY : ∀ n, ‖A n * Y n‖ ≤ K*K := fun n =>
    (norm_mul_le _ _).trans (mul_le_mul (hA _) (hY _) (norm_nonneg _) ((norm_nonneg (A n)).trans (hA n)))
  have h₀ := (bounded_sublinear (b:=b) (z:=z) (Δ:=Δ)
    (A:=fun n => A n * Y n) hAY).one c hν hν' ht hz he
  have h₁ := sublinear.right (passAt (M+1) η v d true (leftI α) (leftJ α)) Y
    (strict_small hu ha hx true _ _).2 hY c hν hν' ht hz he
  have h₂ := (((strict_small hu ha hx false (rightI α) (rightJ α)).1).multiply
    (X:=A) hA).one c hν hν' ht hz he
  exact (h₀.scale (deriv (w α) 0)).plus ((h₁.plus h₂).scale (w α 0))

#print axioms bounded_sublinear
#print axioms insertion_tiny
end XXZ.StringsIX.Resonance.Opp.General
end
