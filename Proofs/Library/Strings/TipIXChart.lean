import StringsIX.ClusterIXContinuation
import StringsIX.TipIXWords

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

def project (h : Perron F) (T : E →L[ℂ] E) :=
  (h.scalar T)⁻¹ • (inverseAt F T * F.P * inverseAt F T)

theorem project_eq [CompleteSpace E] (h : Perron F) (g : Perron J)
    (hi : IsUnit (1-J.T+F.P)) : project h J.T = J.P :=
  (projection_formula g.gap h.projection hi).2.symm

structure Chart (V : ℂ → Cluster.Flow E G) (L : ℂ → E →L[ℂ] ℂ) (R : ℂ → E)
    (A : ℂ → E →L[ℂ] E) (t : ℂ) : Prop where
  sites : AnalyticSites V t
  left : AnalyticAt ℂ L t
  right : AnalyticAt ℂ R t
  proj : AnalyticAt ℂ A t
  den : L t (A t (R t)) ≠ 0

theorem chart_near [CompleteSpace E] [CompleteSpace G]
    (h : Perron F) (hs : AnalyticSites V a)
    (hL : AnalyticAt ℂ L a) (hR : AnalyticAt ℂ R a)
    (ht : (V a).transfer = F.T) (hl : L a = F.left) (hr : R a = F.right) :
    ∀ᶠ t in 𝓝 a, IsUnit (1-(V t).transfer+F.P) ∧
      Chart V L R (fun w => project h (V w).transfer) t := by
  let T (t : ℂ) := (V t).transfer
  have hi : IsUnit (1-T a+F.P) := by unfold T;rw [ht];exact projection_unit h.gap
  have hn : h.scalar (T a) ≠ 0 := by
    unfold T
    rw [ht]
    exact (projection_formula h.gap h.projection (projection_unit h.gap)).1
  have hc : ContinuousAt (fun t => 1-T t+F.P) a :=
    (continuousAt_const.sub hs.transfer.continuousAt).add continuousAt_const
  have hu : ∀ᶠ t in 𝓝 a, IsUnit (1-T t+F.P) := hc.eventually (Units.isOpen.eventually_mem hi)
  have hp : AnalyticAt ℂ (fun t => project h (T t)) a := by
    have hh := Perron.inverse_regular hs.transfer hi
    exact ((h.scalar_regular hs.transfer hi).inv hn).smul ((hh.mul analyticAt_const).mul hh)
  have hd : L a (project h (T a) (R a)) ≠ 0 := by
    unfold T
    rw [hl,hr,ht,project_eq h h (projection_unit h.gap)]
    exact h.amplitude_ne
  have hq := (analytic_apply hL (analytic_apply hp hR)).continuousAt.eventually_ne hd
  filter_upwards [hu,hs.near,hL.eventually_analyticAt,hR.eventually_analyticAt,
    hp.eventually_analyticAt,hq] with t hv h₁ h₂ h₃ h₄ h₅
  exact ⟨hv,h₁,h₂,h₃,h₄,h₅⟩

#print axioms project_eq
#print axioms chart_near
end SeriesEnd
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
