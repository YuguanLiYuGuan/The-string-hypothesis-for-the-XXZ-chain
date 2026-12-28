import StringsIX.CoreMirror
import StringsIX.ClusterIXUniform
import StringsIX.ClusterIXPublished

/-! Reflection transfers a single forward bulk estimate to both passes
with exactly the same limit and constants. All the local return bounds
are obtained from uniform_returns. -/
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
variable {a r : Bool} {b z w Δ γ : ℝ}

theorem translated_array (c : Model) (r a : Bool) :
    c.array r a = translates r (c.localOps r a) := by
  funext n k i
  have he : (index r (n-k) i).val =
      (if r then i.val else n-(i.val+k+1)) := by
    cases r <;> simp [index,Fin.rev]
    omega
  unfold array
  rw [he]
  exact atSites_cast r _ _ _ (insert_length r i)

theorem reflect_array (c : Model) (a : Bool) (n k : ℕ) (i : Fin (n-k)) :
    Bond.reflect n (c.array false a n k i.rev) = c.array true a n k i := by
  have h : (index false (n-k) i.rev).val = i.val := by simp [index]
  have hl : i.val+(k+1) ≤ n := by omega
  unfold array
  rw [h]
  change Bond.reflect n (atSites (order false n) i.val (c.O a (k+1))) =
    atSites (order true n) i.val (c.O a (k+1))
  rw [atSites,atSites,dite_eq_left hl,dite_eq_left hl]
  rfl

theorem reflected_one {Z : ℕ → ℂ}
    (h : OnePoint (freeExponent b w Δ) (c.array false a) Z C γ) :
    OnePoint (freeExponent b w Δ) (c.array true a) Z C γ := by
  intro n k l i hi hi'
  have hv : i.rev.val = n-k-1-i.val := by simp only [Fin.val_rev]; omega
  rw [← c.reflect_array,reflect_mean,reflect_norm]
  exact h n k l i.rev (by omega) (by omega)

def uniformBulk (b z Δ : ℝ) :=
  ∃ C γ : ℝ, 1 ≤ C ∧ 0 < γ ∧ ∀ᶠ w in 𝓝 z,
    let H := freeExponent b w Δ
    (∀ X : (k : ℕ) → Physical (k+1), (∀ k, Preserves (X k)) →
      OnePoint H (translates false X) (bulkMean H (translates false X)) C γ) ∧
    (∀ n, TwoPoint (H n) C γ)

def localSeries (c : Model) (a : Bool) (b z Δ : ℝ) :=
  bulkMean (freeExponent b z Δ) (c.array false a)

def mu (c : Model) (a : Bool) (b z Δ : ℝ) := ∑' k, c.localSeries a b z Δ k

theorem strip.localEstimates (h : c.strip) (hU : uniformBulk b z Δ) (a r : Bool) :
    ∃ T C γ δ, c.Estimates r a b z Δ T C γ δ
      (fun w => c.localSeries a b w Δ) := by
  obtain ⟨T,δ,hT,hδ,hr⟩ := uniform_returns h r a b z Δ
  obtain ⟨C,γ,hC,hγ,hW⟩ := hU
  refine ⟨T,C,γ,δ,hT.le,hδ,hC,hγ,hr,?_,hW.mono (fun _ hw => hw.2)⟩
  filter_upwards [hW] with w hw
  have hb := hw.1 (c.localOps false a) (c.local_charge false a)
  rw [← c.translated_array] at hb
  cases r
  · exact hb
  exact reflected_one hb

theorem strip.means (h : c.strip) (hu : uniformBulk b z Δ) (a : Bool) :
    c.localMean a b z Δ (c.mu a b z Δ) := by
  intro r _
  obtain ⟨T,C,γ,δ,he⟩ := h.localEstimates hu a r
  exact ⟨T,C,γ,δ,_,he,rfl⟩

theorem strip.continuous_mu (h : c.strip) (hu : uniformBulk b z Δ) (a : Bool) :
    ContinuousAt (fun w => c.mu a b w Δ) z := by
  obtain ⟨_,_,_,_,he⟩ := h.localEstimates hu a false
  exact he.continuous

#print axioms reflected_one
#print axioms strip.means
#print axioms strip.continuous_mu
end XXZ.StringsIX.Resonance.Model
end
