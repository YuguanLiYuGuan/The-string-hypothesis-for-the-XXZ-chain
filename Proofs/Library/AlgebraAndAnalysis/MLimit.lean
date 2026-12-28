import XXZ.PhaseFourSiteJacobian

/-! Limit before identifying the two determinants at the central angle.
Use the same domain isomorphism in the two determinants, as in the
order calculation of Step61.Chart.Jac.order_of_branch. -/
noncomputable section
open Polynomial Filter Module
open scoped Topology
namespace XXZ.Paper93B.String
open Step37 Step37.FcWronskian Step60.Fusion Step61 Step61.Chart Step61.Auxiliary
open Step61.Orbit Step61.Site Step61.Chart.Jac
variable {n m d k : ℕ} {A B : ℂ → ℂ[X]} {w : Normal n m k 0}
    {x : Param n m k 0} {a : ℂ → Param n m k 0}
set_option maxHeartbeats 1100000

def chartConstant (e : Values n 0 ≃ₗ[ℂ] Param n m k 0)
    (w : Normal n m k 0) (d : ℕ) (p x : Param n m k 0) : ℂ :=
  jac ((baseEquiv n).symm.trans e) (output w d) (angle d m,p) /
    jac e (baseRaw w d) (angle d m,x)

theorem chart_limit (hm : 2 ≤ m) (hd : d.Coprime m)
    (h : Base d (A (angle d m)) (B (angle d m)) w x)
    (ha : Lift d A B w x a) (hr : Directions d w (a (angle d m)))
    (e : Values n 0 ≃ₗ[ℂ] Param n m k 0) :
    chartConstant e w d (a (angle d m)) x ≠ 0 ∧
    Tendsto (fun z => (δ m z)^((m-2)*k) *
      origJ n z (unscaled n (δ m z)⁻¹ (data n A B z)))
      (𝓝[≠] angle d m) (𝓝 (chartConstant e w d (a (angle d m)) x)) := by
  let α := angle d m
  have hm' : 0 < m := by omega
  have hi := hr.injective hm hd h.bound
  have hj := h.regular hm'
  let b := (baseEquiv n).symm.trans e
  have hn := jac_ne e hj
  have hnum := jac_ne b hi
  refine ⟨div_ne_zero hnum hn,?_⟩
  let l := fun z => (z,scaleParam (δ m z) (a z))
  have hl : l α = (α,x) := by simp only [l,α,delta_zero hm',ha.initial]
  have hr' := baseRaw_at w hm' d x
  have hs : Tendsto l (𝓝 α) (𝓝 (α,x)) := hl ▸ (scaled_analytic hm hd ha.analytic).continuousAt.tendsto
  have ht := (analytic_jac e hr').continuousAt.tendsto.comp hs
  have hf := output_at w hm hd (a α)
  have hp : Tendsto (fun z => (z,a z)) (𝓝 α) (𝓝 (α,a α)) :=
    tendsto_id.prodMk_nhds ha.analytic.continuousAt.tendsto
  have hu := (analytic_jac b hf).continuousAt.tendsto.comp hp
  apply ((hu.div ht hn).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [delta_event hm hd, ha.decoded.filter_mono nhdsWithin_le_nhds,
    (hp.eventually hf.eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
    (hs.eventually hr'.eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
    (ht.eventually_ne hn).filter_mono nhdsWithin_le_nhds] with z hz h₀ h₁ h₂ h₃
  have hexp : (n:ℤ) - ((2*n-(n-k*m)-2*k:ℕ):ℤ) = -(((m-2)*k:ℕ):ℤ) := by
    rw [PhaseThreeCount.coordinate_exponent hm ((Nat.le_div_iff_mul_le hm').mpr h.bound),
      Nat.cast_mul,Nat.cast_sub hm]
    push_cast
    ring
  have hh := ratio_point hm' hz.1 hz.2 h.bound e d (a z) h₁ h₂ h₃
  rw [hexp,zpow_neg,zpow_natCast] at hh
  rw [←h₀,hh,mul_inv_cancel_left₀ (pow_ne_zero _ hz.2)]
  rfl

end XXZ.Paper93B.String
