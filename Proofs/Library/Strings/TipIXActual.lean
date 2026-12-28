import StringsIX.TipIXStart
import StringsIX.TipIXFinish

noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open Complex Finset Matrix
open Filter hiding join
open Gibbs Gibbs.Bond Product XXZ.StringsIX.Resonance.Model
open Centered Centered.Cluster Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open Metric
namespace SeriesEnd
variable {W : Q.Weights} {b z Δ ρ C K x y : ℝ} {a : ℂ} {d n m k l : ℕ}
variable {r : Bool} {P Q : ChainOp}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
variable {F J : Cluster.Transfer E} {U : Cluster.Flow E G} {V : ℂ → Cluster.Flow E G}
open Bethe
variable {L : ℂ → E →L[ℂ] ℂ} {R : ℂ → E}
variable {A : ℂ → E →L[ℂ] E} {t : ℂ}

/-- Data for unperturbed finite intervals only. The auxiliary operators may be
chosen separately on small real temperature neighbourhoods. -/
def ordinary (z Δ : ℝ) (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] : Prop :=
  ∀ b : ℝ, ∃ V : ℂ → Cluster.Flow E G, ∃ L : ∀ t, Start (V t), ∃ R : ℂ → E,
    AnalyticSites V b ∧ (∀ i j, AnalyticAt ℂ (fun t => (L t).first i j) b) ∧
    AnalyticAt ℂ R b ∧
    ∀ᶠ t : ℝ in 𝓝 b, ∃ F : Cluster.Transfer E, Nonempty (Perron F) ∧
      Nonempty (FreeEntries (freeExponent t z Δ) F (L t)) ∧ R t = F.right

theorem ordinary.ends [CompleteSpace E] [CompleteSpace G] (h : ordinary z Δ E G) :
    FreeAnalytic z Δ := by
  intro b
  obtain ⟨V,L,R,hs,hL,hR,he⟩ := h b
  refine local_ends (initial_analytic hs L hL)
    (analyticAt_const (v:=ContinuousLinearMap.snd ℂ E ℂ))
    (hR.prod (analyticAt_const (v:=(0:ℂ)))) ?_
  filter_upwards [he] with t ht
  obtain ⟨F,⟨hp⟩,⟨A⟩,hr⟩ := ht
  exact ⟨initialTransfer F,⟨hp.initial⟩,⟨A.entries⟩,rfl,congrArg (fun r => (r,(0:ℂ))) hr⟩

#print axioms ordinary.ends
end SeriesEnd
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
