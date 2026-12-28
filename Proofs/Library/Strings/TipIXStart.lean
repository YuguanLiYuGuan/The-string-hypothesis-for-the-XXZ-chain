import StringsIX.TipIXChart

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

open ContinuousLinearMap in
theorem initial_analytic (hs : AnalyticSites V a)
    (J₀ : ∀ t, Start (V t))
    (hl : ∀ i j, AnalyticAt ℂ (fun t => (J₀ t).first i j) a) :
    AnalyticSites (fun t => (J₀ t).augment) a where
  site i j := by
    have hj : AnalyticAt ℂ (fun t => ((V t).site i j).prod ((J₀ t).first i j)) a :=
      ((prodₗᵢ (𝕜:=ℂ) (E:=G) (F:=G) (G:=ℂ) ℂ).toLinearIsometry.toContinuousLinearMap.analyticAt _).comp
        ((hs.site i j).prod (hl i j))
    exact analytic_comp hj analyticAt_const
  inc := ((prodMapL ℂ E G ℂ ℂ).analyticAt _).comp
    (hs.inc.prod (analyticAt_const (v:=(1:ℂ →L[ℂ] ℂ))))
  res := ((prodMapL ℂ G E ℂ ℂ).analyticAt _).comp
    (hs.res.prod (analyticAt_const (v:=(1:ℂ →L[ℂ] ℂ))))

#print axioms initial_analytic
end SeriesEnd
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
