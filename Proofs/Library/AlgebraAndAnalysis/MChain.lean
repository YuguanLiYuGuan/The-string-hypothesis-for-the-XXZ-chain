import XXZ.Paper93BMActual

/-! The numerator in the chart ratio. Keep the full derivative, including
all high coefficients. The calculation follows the chain rule in
Centre.full_chain before the passage to an operator norm. -/
noncomputable section
open Polynomial Filter Module
open scoped Topology
namespace XXZ.Paper93B.String
open Step37 Step37.FcWronskian Step60.Fusion Step61 Step61.Chart Step61.Auxiliary
open Step61.Orbit Step61.Site Step61.Chart.Jac
variable {n m d k : ℕ} {A B : ℂ → ℂ[X]} {w : Normal n m k 0}
    {x : Param n m k 0} {a : ℂ → Param n m k 0}
set_option maxHeartbeats 1100000
open Step33 Step34 Centre Step65.Orbits Step65.Orbits.Nodes Step65.Orbits.Rational

def siteOrder (n : ℕ) : Limit.Point n ≃ₗ[ℂ] Values n 0 where
  toFun x i := x (baseIndex n i)
  invFun := baseCoeffs
  left_inv x := by funext i; simp [baseCoeffs]
  right_inv x := by funext i; simp [baseCoeffs]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def encodeDet (l : Values n 0 ≃ₗ[ℂ] Param n m k 0) (w : Normal n m k 0)
    (d : ℕ) (V : ℂ[X]) (u : Param n m k 0) :=
  LinearMap.det (((siteOrder n).trans l).toLinearMap.comp
    (fderiv ℂ (encodeInput w d V) u).toLinearMap)

theorem numerator (q : Shape) (w : Normal q.n q.m q.k 0) (u : Param q.n q.m q.k 0)
    {V : ℂ[X]} (hv : V.degree < q.m) (hc : Corrects q.m q.d V)
    (l : Values q.n 0 ≃ₗ[ℂ] Param q.n q.m q.k 0) :
    jac ((baseEquiv q.n).symm.trans l) (output w q.d) (q.η,u) =
    LinearMap.det (q.dΦ (encodeInput w q.d V u)).toLinearMap * encodeDet l w q.d V u := by
  let π := (siteOrder q.n).toLinearMap.toContinuousLinearMap
  let E := encodeInput w q.d V
  have ha : AnalyticAt ℂ E u :=
    Family.encoded_at q.pos (Nat.zero_le q.k) w q.d V analyticAt_id
  have hs := q.analytic_Φ (E u)
  have ht : (fun x => atChart w q.d (q.η,x)) = π ∘ q.Φ ∘ E :=
    funext (chart_site_part q.hm q.hd q.hk hv hc w)
  have h := partial_has (chart_analytic q.hm q.hd w u)
  unfold Shape.η at ht
  rw [ht] at h
  have hd := h.unique (π.hasFDerivAt.comp u
    (hs.differentiableAt.hasFDerivAt.comp u ha.differentiableAt.hasFDerivAt))
  let e := (siteOrder q.n).trans l
  let D := (q.dΦ (E u)).toLinearMap
  let F := (fderiv ℂ E u).toLinearMap
  have he : ((baseEquiv q.n).symm.trans l).toLinearMap.comp
      (partialMap (output w q.d) (q.η,u)).toLinearMap =
      (e.toLinearMap ∘ₗ D ∘ₗ e.symm.toLinearMap) ∘ₗ (e.toLinearMap ∘ₗ F) := by
    apply LinearMap.ext
    intro v
    change l ((baseEquiv q.n).symm (partialMap (output w q.d) (q.η,u) v)) =
      e (D (e.symm (e (F v))))
    unfold Shape.η
    rw [← partial_chart q.hm q.hd,LinearEquiv.symm_apply_apply,hd,
      LinearEquiv.symm_apply_apply]
    rfl
  rw [jac,he,LinearMap.det_comp,LinearMap.det_conj]
  rfl

end XXZ.Paper93B.String
