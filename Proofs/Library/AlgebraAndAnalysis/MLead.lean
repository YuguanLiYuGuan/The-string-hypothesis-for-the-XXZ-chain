import XXZ.Paper93BMMember

/-! Put the limit into the original Q,T coefficient coordinates and
take δ itself as the local variable. -/
noncomputable section
open Polynomial Filter Module
open scoped Topology
namespace XXZ.Paper93B.String
open Step37 Step37.FcWronskian Step60.Fusion Step61 Step61.Chart Step61.Auxiliary
open Step61.Orbit Step61.Site Step61.Chart.Jac
variable {n m d k : ℕ} {A B : ℂ → ℂ[X]} {w : Normal n m k 0}
    {x : Param n m k 0} {a : ℂ → Param n m k 0}
set_option maxHeartbeats 1100000
open Step33 Step34 Centre Step65.Orbits.Rational

def scaledDet (m k : ℕ) (e : ℂ → ℂ) (v : SiteVariables n → Values n 0) (t : ℂ) :=
  t^((m-2)*k) * (Step65.Det.J (Complex.cosh (e t)) (unscaled n t⁻¹ (v (t,0)))).det

theorem line_limit (hm : 2 ≤ m) (hd : d.Coprime m)
    (h : Base d (A (angle d m)) (B (angle d m)) w x)
    (ha : Lift d A B w x a) (hr : Directions d w (a (angle d m)))
    {e : ℂ → ℂ} (he₀ : e 0 = angle d m) (he : AnalyticAt ℂ e 0)
    (her : ∀ᶠ t in 𝓝 0, δ m (e t) = t)
    {v : SiteVariables n → Values n 0} (hv : JointLine n A B e v)
    (l : Values n 0 ≃ₗ[ℂ] Param n m k 0) :
    chartConstant l w d (a (angle d m)) x ≠ 0 ∧
    Tendsto (scaledDet m k e v) (𝓝[≠] (0:ℂ)) (𝓝 (chartConstant l w d (a (angle d m)) x)) := by
  have ht : Tendsto e (𝓝[≠] 0) (𝓝[≠] angle d m) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · rw [← he₀]
      exact he.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [her.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hne
    show e t ≠ angle d m
    intro hx
    rw [hx,delta_zero (by omega : 0 < m)] at ht
    exact (show t ≠ 0 from hne) ht.symm
  obtain ⟨hne,hlim⟩ := chart_limit hm hd h ha hr l
  refine ⟨hne,(hlim.comp ht).congr' ?_⟩
  filter_upwards [ht.eventually (delta_event hm hd),her.filter_mono nhdsWithin_le_nhds,
    hv.2.1.filter_mono nhdsWithin_le_nhds] with t hz ht' hv'
  simp only [Function.comp_apply,scaledDet,ht',hv',Site.origJ_det hz.1]

theorem chart_exists (hm : 2 ≤ m) (hk : k*m ≤ n) :
    Nonempty (Values n 0 ≃ₗ[ℂ] Param n m k 0) := by
  apply FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
  rw [param_dim (by omega) hk (Nat.zero_le k)]
  simp [Values,Var,Idx,two_mul]

end XXZ.Paper93B.String
