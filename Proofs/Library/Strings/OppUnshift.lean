import StringsIX.OppStrictConvergence
import StringsIX.SplitIXDerUniform

/-! Return from the normalized spectral strip to the original variable,
including the factor two in the logarithmic derivative. -/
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
open Segment.Plane.Origin

def cycle (M : ℕ) (t : ℝ) (w : ℂ) := 2*w+(M+2:ℂ)*anisotropy t

lemma inverse_cycle (M : ℕ) (t : ℝ) (w : ℂ) :
    Twisted.start M t (cycle M t w) = w := by
  unfold Twisted.start cycle
  ring

theorem cycle_strip (M : ℕ) (t : ℝ) (phaseBit : Bool) (δ : ℝ) :
    Set.MapsTo (cycle M t) (Twisted.strip M phaseBit t δ) (Twisted.domain phaseBit δ) := by
  intro v hv
  constructor
  · simp [cycle,anisotropy,hv.1]
  simpa [cycle,anisotropy,Twisted.height] using hv.2

lemma pass_segment {w : ℂ} (hw : w ∈ Twisted.strip M phaseBit t δ) :
    let y := Twisted.height M phaseBit t w
    Set.MapsTo (vertical (Segment.Plane.Origin.center w y)) (Set.uIcc 0 y)
      (Twisted.strip M phaseBit t δ) := by
  intro y r hr
  constructor
  · simpa [vertical,Segment.Plane.Origin.center] using hw.1
  have he : Twisted.height M phaseBit t (vertical (Segment.Plane.Origin.center w y) r) = r := by
    simp [vertical,Segment.Plane.Origin.center,y,Twisted.height]
    ring
  rw [he]
  have hz : |y| < δ := hw.2
  rw [abs_lt] at hz ⊢
  rcases le_total 0 y with h|h
  · rw [Set.uIcc_of_le h] at hr
    exact ⟨by linarith [hr.1],by linarith [hr.2]⟩
  rw [Set.uIcc_of_ge h] at hr
  exact ⟨by linarith [hr.1],by linarith [hr.2]⟩

theorem original_difference    (hn : Complex.sinh (Complex.I*t) ≠ 0) (ht' : 0 ≤ t)
    (h : ∀ L, Fixed periodic L (m L) t a g (V L) (f L) (q L))
    (hm : ∀ L, m L ≤ L)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (Line.phase phaseBit) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|)
    (hu : uniformBulk b z (Real.cos t))
    (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos t)) (ν-1/2) z)
    (hi : Product.ScalarQuotient.Interior (M+1) (anisotropy t))
    {w : ℂ} (hw : w ∈ Twisted.strip M phaseBit t δ)
    (he : ∀ᶠ j in large (law (m:=m) periodic t a g V b),
      let v := Segment.Plane.Origin.center w (Twisted.height M phaseBit t w)
      ‖factor periodic (M+1) j.1 t a g (f j.1 j.2) 0 v‖ =
        ‖factor periodic (M+1) j.1 t a g (f j.1 j.2) 1 v‖) :
    let y := Twisted.height M phaseBit t w
    let v := Segment.Plane.Origin.center w y
    let F := fun (j : Sigma (fun L => Sector L (m L))) => factor periodic (M+1) j.1 t a g (f j.1 j.2)
    Difference (large (law periodic t a g V b)) (fun j => scale periodic j.1) v y
      (fun j => F j 0) (fun j => F j 1)
      (fun j x => product periodic (M+1) j.1 t a g (vertical v x) (f j.1 j.2))
      (fun x => centre hi (vertical v x) b (Real.cos t) z) := by
  intro y v F
  have hc := cycle_strip M t phaseBit δ
  have hf : Continuous (cycle M t) := by unfold cycle; fun_prop
  have ht₁ := (product_local b hn ht' h hm (interior_of_limit hν hν' ht) hp hd).comp
    _ hc hf.continuousOn
  have ht₂ := (difference_limit hn ht' h hm hp hd hu hν hν' ht hz hi).comp _ hc hf.continuousOn
  refine SplitIX.vertical_difference (d:=fun u => centre hi u b (Real.cos t) z)
    (l:=large (law (m:=m) periodic t a g V b)) (s:=fun j => scale periodic j.1)
    (A:=fun j => F j 0) (B:=fun j => F j 1)
    (H:=fun j => den periodic (M+1) j.1 t a g)
    (P:=fun j u => product periodic (M+1) j.1 t a g u (f j.1 j.2))
    (Twisted.strip_open M phaseBit t δ) (pass_segment hw) he
    (Eventually.of_forall fun j => factors (U:=Twisted.strip M phaseBit t δ) (fun _ hx => hx.1) ((h j.1).analytic j.2)
      periodic (M+1) j.1 t a g) (ht₁.congr ?_) (ht₂.congr ?_)
  · intro j u _
    simp only [Function.comp_apply,stripProduct,inverse_cycle]
  intro j u hu'
  simp only [Function.comp_apply,F]
  rw [strip_difference (hc hu').1 ((h j.1).analytic j.2),difference_eq hu'.1 ((h j.1).analytic j.2)]
  simp only [stripProduct,dLimit,inverse_cycle]

#print axioms original_difference
end XXZ.StringsIX.Resonance.Opp.General
end
