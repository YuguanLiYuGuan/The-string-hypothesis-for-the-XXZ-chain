import StringsIX.CoreBulk
import StringsIX.CoreBlocks
import StringsIX.CenterTheorem
import StringsIX.ClusterIXProduct
import StringsIX.ThermoConclusion

/-! Reduction to a compact family of ordinary free-end spin traces.
At inverse temperature zero these analytic inputs disappear completely. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Inversion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm.Line
open Complex Matrix Finset Product XXZ.StringsIX.Returns Reorder.Fusion
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {c : Model} {n m : ℕ}

open Filter hiding join
variable {S : Product.State} {B C K : ℝ}

open Centered Centered.Cluster
variable {b z Δ : ℝ}

theorem bulk_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [Nontrivial E]
    {I : Set ℝ} [CompactSpace I] [Nonempty I]
    {F : I → Transfer E} {D : ℝ} (hI : I ∈ 𝓝 z)
    (h : Cluster.Family F) (hD : 0 ≤ D)
    (rep : ∀ t : I, Representation (freeExponent b t.val Δ) false (F t) D) :
    uniformBulk b z Δ := by
  obtain ⟨K,g,hK,hg,ha⟩ := h.intervals (fun t : I => free_self b t.val Δ) hD rep
  refine ⟨K,g,hK,hg,?_⟩
  filter_upwards [hI] with w hw
  exact ha ⟨w,hw⟩

theorem bulk_zero (z Δ : ℝ) : uniformBulk 0 z Δ := by
  refine ⟨1,1,le_rfl,zero_lt_one,Eventually.of_forall fun w => ⟨?_,product_two w Δ⟩⟩
  intro X _
  have h := product_one w Δ false X
  rw [bulk_unique zero_lt_one (translates_inserted false X) h]
  exact h

theorem mu_zero (c : Model) (a : Bool) (z Δ : ℝ) :
    c.mu a 0 z Δ = ∑' k, mean (freeExponent 0 z Δ (k+1)) (c.localOps false a k) := by
  have h := product_one z Δ false (c.localOps false a)
  unfold mu localSeries
  rw [c.translated_array]
  rw [bulk_unique zero_lt_one (translates_inserted false (c.localOps false a)) h]

#print axioms bulk_family
#print axioms bulk_zero
#print axioms mu_zero
end XXZ.StringsIX.Resonance.Model
end
