import StringsIX.ClusterIXAnalytic
import Mathlib.Analysis.Analytic.ChangeOrigin

/-! A common neighbourhood works for all block lengths. Bound the
four site maps and the scalar denominator first, then take arbitrary
finite products. The constants may depend on the centre. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass Bond
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n d e m p q k : ℕ} {C D γ : ℝ}
variable {H : Product.State}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
variable {F : Transfer E} {U : Flow E G} {W : ℂ → Flow E G} {z : ℂ}

def Flow.cost (U : Flow E G) : ℝ :=
  (∑ a : Bool, ∑ b : Bool, ‖U.site a b‖) + ‖U.res‖ * ‖U.inc‖

theorem Flow.cost_nonneg (U : Flow E G) : 0 ≤ U.cost := by unfold cost;positivity

theorem Flow.operator_bound (hd : U.cost ≤ D) {X : Physical d} (hX : Preserves X) :
    ‖U.operator X‖ ≤ (4*D)^(d+1)*‖X‖ := by
  have hp := U.cost_nonneg.trans hd
  have hs (a b : Bool) : ‖U.site a b‖ ≤ D := by
    have hx : ‖U.site a b‖ ≤ ∑ j, ‖U.site a j‖ :=
      single_le_sum (fun _ _ => norm_nonneg _) (mem_univ b)
    have hy : (∑ j, ‖U.site a j‖) ≤ ∑ i, ∑ j, ‖U.site i j‖ :=
      single_le_sum (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ a)
    exact (hx.trans hy).trans ((le_add_of_nonneg_right (by positivity)).trans hd)
  have hr : ‖U.res‖ * ‖U.inc‖ ≤ D :=
    (le_add_of_nonneg_left (show 0 ≤ ∑ i, ∑ j, ‖U.site i j‖ by positivity)).trans hd
  exact assemble_le hp (fun x y _ => U.block_norm hp hs hr x y) hX

theorem AnalyticSites.cost (h : AnalyticSites W z) :
    ContinuousAt (fun t => (W t).cost) z := by
  have hs : ContinuousAt (fun t => ∑ a : Bool, ∑ b : Bool, ‖(W t).site a b‖) z :=
    tendsto_finsetSum univ fun a _ => tendsto_finsetSum univ fun b _ =>
      (h.site a b).continuousAt.norm.tendsto
  exact hs.add (h.res.continuousAt.norm.mul h.inc.continuousAt.norm)

theorem AnalyticSites.near [CompleteSpace E] [CompleteSpace G] (h : AnalyticSites W z) :
    ∀ᶠ t in 𝓝 z, AnalyticSites W t := by
  have hs : ∀ᶠ t in 𝓝 z, ∀ a b, AnalyticAt ℂ (fun w => (W w).site a b) t :=
    eventually_all.mpr fun a => eventually_all.mpr fun b => (h.site a b).eventually_analyticAt
  filter_upwards [hs,h.inc.eventually_analyticAt,h.res.eventually_analyticAt] with t ha hb hc
  exact ⟨ha,hb,hc⟩

namespace Perron

def cost (h : Perron F) (T : E →L[ℂ] E) : ℝ :=
  ‖h.u‖ * ‖inverseAt F T‖ * ‖inverseAt F T‖ * ‖h.v‖ * ‖(h.scalar T)⁻¹‖

theorem cost_nonneg (h : Perron F) (T : E →L[ℂ] E) : 0 ≤ h.cost T := by
  unfold cost
  positivity

theorem local_le (h : Perron F) (T A : E →L[ℂ] E) :
    ‖h.localValue T A‖ ≤ h.cost T * ‖A‖ := by
  let R := inverseAt F T
  have ha := (A.le_opNorm (R h.v)).trans (mul_le_mul_of_nonneg_left
    (R.le_opNorm h.v) (norm_nonneg _))
  have hr := (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
  have hu := (h.u.le_opNorm _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
  rw [localValue,div_eq_mul_inv,norm_mul]
  refine (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans_eq ?_
  unfold cost R
  ring

theorem operator_bound (h : Perron F) {T : E →L[ℂ] E} (hd : U.cost ≤ D)
    (hb : h.cost T ≤ C) (hc : 1 ≤ C) {X : Physical d} (hX : Preserves X) :
    ‖h.localValue T (U.operator X)‖ ≤ (C*(4*D))^(d+1)*‖X‖ := by
  refine (h.local_le T _).trans ?_
  rw [mul_pow,mul_assoc]
  have hp := U.cost_nonneg.trans hd
  have hm : C ≤ C^(d+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hc (show 1 ≤ d+1 by omega)
  exact mul_le_mul (hb.trans hm) (Flow.operator_bound hd hX) (norm_nonneg _) (by positivity)

theorem cost_continuous [CompleteSpace E] (h : Perron F) {T : ℂ → E →L[ℂ] E}
    (ht : AnalyticAt ℂ T z) (hi : IsUnit (1-T z+F.P)) (hn : h.scalar (T z) ≠ 0) :
    ContinuousAt (fun t => h.cost (T t)) z := by
  have hr := (inverse_regular ht hi).continuousAt.norm
  have hd := ((h.scalar_regular ht hi).continuousAt.inv₀ hn).norm
  exact ((((continuousAt_const.mul hr).mul hr).mul continuousAt_const).mul hd)

end Perron

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Flow.cost_nonneg
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Flow.operator_bound
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.AnalyticSites.cost
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.AnalyticSites.near
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Perron.cost_nonneg
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Perron.local_le
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Perron.operator_bound
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Perron.cost_continuous
end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
end
