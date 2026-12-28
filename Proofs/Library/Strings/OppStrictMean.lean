import StringsIX.OppStrictP
import StringsIX.OppIXGeneralElement

/-! The antisymmetric insertion in (split) at every strict comparison.
No exceptional set in the Bethe roots occurs in this estimate. -/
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


variable {a g δ : ℝ}

-- Model.tiny only uses the sector projection. By element_model
-- this projection is definitionally independent of the index.
private def projectionIndex : Model where
  per := false
  L := 0
  N := 0
  p := 1
  s := 2
  t := Real.pi/2
  b := 0
  d := 0
  w := 1
  hs := by decide
  hp := by norm_num; ring
  hn := by
    rw [mul_comm,Complex.sinh_mul_I,←Complex.ofReal_sin,Real.sin_pi_div_two]
    simp
  hw := by simp

theorem centered_insertion
    (hn : Complex.sinh (Complex.I*t) ≠ 0)
    (h : ∀ L, Fixed periodic L (m L) t a g (V L) (f L) (q L))
    (hu : uniformBulk b z (Real.cos t))
    (ha : PassNorm.Admissible (M+1) phaseBit t y) (hx : x ≠ 0)
    (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos t)) (ν-1/2) z) :
    let v := Line.point (M+1) phaseBit t x y
    let d := strictMean ha x b (Real.cos t) z
    Vanishing (law periodic t a g V b) (fun L i =>
      deriv (General.value periodic (M+1) L t a g v (f L i)) 0 / (mult periodic * (L:ℂ))
        - d * product periodic (M+1) L t a g v (f L i)) := by
  intro v d
  have hv : v.re ≠ 0 := by simp [v,Line.point,anisotropy,hx]
  have he := residual_tiny projectionIndex hn h hu ha hx hν hν' ht hz
  refine (negligible_scaled he (mult periodic)).congr ?_
  filter_upwards [eventually_gt_atTop 0] with L hL i
  exact error_scaled hn hv hL (h L) (M+1) i d

theorem start_eq {v : ℂ} (M : ℕ) (phaseBit : Bool) (t : ℝ) :
    Twisted.start M t v = Line.point (M+1) phaseBit t v.re (v.im-Line.phase phaseBit) := by
  unfold Twisted.start Line.point
  rw [add_sub_cancel,Nat.cast_succ,Complex.re_add_im]
  ring

def density (ha : PassNorm.Admissible (M+1) phaseBit t y) (x b z : ℝ) :=
  strictMean ha x b (Real.cos t) z

theorem opposite_tends
    (hn : Complex.sinh (Complex.I*t) ≠ 0) (ht' : 0 ≤ t)
    (h : ∀ L, Fixed periodic L (m L) t a g (V L) (f L) (q L))
    (hm : ∀ L, m L ≤ L)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (Line.phase phaseBit) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|)
    (hu : uniformBulk b z (Real.cos t))
    (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos t)) (ν-1/2) z)
    {v : ℂ} (hv : v ∈ Twisted.domain phaseBit δ) :
    let ha := Gibbs.Bond.admissible_width (Nat.succ_pos M) hp hd hv.2
    Vanishing (law periodic t a g V b) (fun L i =>
      deriv (General.value periodic (M+1) L t a g (Twisted.start M t v) (f L i)) 0 /
        (mult periodic * (L:ℂ)) - density ha v.re b z) := by
  intro ha
  have pe := product_tends b hn ht' h hm (Gibbs.Bond.interior_of_limit hν hν' ht) hp hd hv
  have he := centered_insertion hn h hu ha hv.1 hν hν' ht hz
  rw [← start_eq] at he
  refine (he.add (pe.left (density ha v.re b z))).congr ?_
  filter_upwards with L i
  unfold density
  ring

#print axioms centered_insertion
#print axioms opposite_tends
end XXZ.StringsIX.Resonance.Opp.General
end
