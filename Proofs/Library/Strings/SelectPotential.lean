import StringsIX.SelectSamples
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Reflection passes from finite logarithms to the limiting potential
as an equality of almost-everywhere classes. Local convergence of the
functions in Lᵖ is an input. No gradient estimate is needed for this
consequence of the real structure. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

open MeasureTheory Metric
open scoped ENNReal

theorem reflect_limit {v : ℕ → ℂ → ℝ} {V : ℂ → ℝ}
    (h : ∀ n z, v n (conj z) = v n z)
    (hc : ∀ r : ℕ, TendstoInMeasure (volume.restrict (closedBall 0 r)) v atTop V) :
    ∀ᵐ z ∂volume, V (conj z) = V z := by
  have hμ : MeasurePreserving (conj : ℂ → ℂ) := Complex.conjLIE.measurePreserving
  have hr (r : ℕ) : ∀ᵐ z ∂volume, z ∈ closedBall (0:ℂ) r → V (conj z) = V z := by
    obtain ⟨σ,_,hσ⟩ := (hc r).exists_seq_tendsto_ae
    have ha := (ae_restrict_iff' measurableSet_closedBall).mp hσ
    filter_upwards [ha,hμ.quasiMeasurePreserving.ae ha] with z hz he hz'
    have hh : conj z ∈ closedBall (0:ℂ) r := by
      simpa only [mem_closedBall,dist_zero_right,Complex.norm_conj] using hz'
    exact tendsto_nhds_unique_of_eventuallyEq (he hh) (hz hz')
      (Eventually.of_forall fun n => h (σ n) z)
  filter_upwards [ae_all_iff.mpr hr] with z hz
  obtain ⟨r,hr'⟩ := exists_nat_gt ‖z‖
  exact hz r (by rw [mem_closedBall,dist_zero_right]; exact hr'.le)

variable {m : ℕ → ℕ} {per : Bool} {t b d : ℝ}
  {W : ∀ n, Frame n (m n)} {f : Ends.Values m} {c : ∀ n, Coeff n (m n)}

def potential (per : Bool) (t b d : ℝ) (f : Ends.Values m) (c : ∀ n, Coeff n (m n))
    (i : ∀ n, Sector n (m n)) (a u : ℕ → ℝ) (n : ℕ) (z : ℂ) :=
  a n * Real.log ‖polynomial per n (m n) t b d (f n) (c n) (i n) z‖ + u n

theorem potential_reflect (h : ∀ n, Fixed per n (m n) t b d (W n) (f n) (c n))
    (i : ∀ n, Sector n (m n)) (a u : ℕ → ℝ) (σ : ℕ → ℕ)
    {V : ℂ → ℝ} {p : ℝ≥0∞} (hp : p ≠ 0)
    (hl : ∀ r : ℕ, Tendsto (fun n => eLpNorm
      (potential per t b d f c i a u (σ n) - V) p (volume.restrict (closedBall 0 r))) atTop (𝓝 0)) :
    ∀ᵐ z ∂volume, V (conj z) = V z := by
  apply reflect_limit (v:=fun n => potential per t b d f c i a u (σ n))
  · intro n z
    unfold potential
    rw [(h (σ n)).conjugate,Complex.norm_conj]
  exact fun r => tendstoInMeasure_of_tendsto_eLpNorm hp (hl r)

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.reflect_limit
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.potential_reflect
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
