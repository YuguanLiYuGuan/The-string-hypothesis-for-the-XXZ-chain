import StringsIX.ImpxIXPhysical
import StringsIX.ImpxIXCircle
import StringsIX.ImpxIXSize

/-! Complex neighbourhood of the infinite-temperature point. The
ordinary denominator is bounded away from zero on one disk for
all lengths at least two. Stabilization of the mixed column derivatives
then gives normal convergence of the trace quotients. None of these
estimates uses a correlation estimate at nonzero thermal parameter. -/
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
variable {W : Q.Weights} {m n R : ℕ} {y : ℂ}

theorem D_lower (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ u : ℂ, ‖u‖ ≤ ρ → ∀ R, 2 ≤ R → 2 ≤ ‖D W z R u‖ := by
  obtain ⟨M,hM,h⟩ := D_bound hW hw z
  have hA : 1 ≤ 2*M^3 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hM)
  refine split_nonzero (f:=D W z) zero_lt_one hA
    (fun r _ u => (D_analytic W z r u).differentiableAt)
    (fun _ hr => D_zero_large hW hw z hr) ?_
    (fun _ _ _ hr hs => discrepancy_zero hW hw z hr hs)
  intro r s hr hsr hrs v hv
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul]
  refine (add_le_add (h (r+s) (by omega) v hv) (mul_le_mul
    (h r hr v hv) (h s (by omega) v hv) (norm_nonneg _) (by positivity))).trans ?_
  rw [←pow_add,←two_mul,mul_pow,←pow_mul]
  have h₂ : (2:ℝ) ≤ 2^r := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ r by omega)
  exact mul_le_mul h₂ (pow_le_pow_right₀ hM (by omega)) (by positivity) (by positivity)

theorem ratio_jet (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ)
    (hy : Good W (m+1) y) (hn : n < R) :
    iteratedDeriv n (ratioC W z (R+1) m y) 0 = iteratedDeriv n (ratioC W z R m y) 0 := by
  have h (r : ℕ) : AnalyticAt ℂ (ratioC W z r m y) 0 :=
    (partition_entire (J W y) (gibbs (jointField r m z)) 0).div
      (D_analytic W z r 0) (partition_zero (ordinaryJ W) (Grid.field r z))
  have he := stable hW hw z hy (show n < R+1 by omega) hn
  rw [show Chain.ratio (model W) z (R+1) (m+1) y = _ from
      funext (ratio_real W z (R+1) m y),
    show Chain.ratio (model W) z R (m+1) y = _ from funext (ratio_real W z R m y),
    restrict_jet (h _),restrict_jet (h _)] at he
  exact he

theorem uniform_zero (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) (hy : Good W (m+1) y) :
    UniformAtZero W z m y (fun b => Z W z b (m+1) y) := by
  obtain ⟨ρ,hρ,hρ',hd⟩ := D_lower hW hw z
  obtain ⟨M,hM,hb⟩ := N_bound hW hw z hy
  have hn (R : ℕ) (hr : 2 ≤ R) (u : ℂ) (hu : ‖u‖ ≤ ρ) : D W z R u ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (hd u hu R hr))
  have ha (R : ℕ) (hr : 2 ≤ R) : DifferentiableOn ℂ (ratioC W z R m y) (closedBall 0 ρ) := by
    intro u hu
    rw [mem_closedBall,dist_zero_right] at hu
    exact ((partition_entire (J W y) (gibbs (jointField R m z)) u).div
      (D_analytic W z R u) (hn R hr u hu)).differentiableAt.differentiableWithinAt
  have hc (R : ℕ) (hr : 2 ≤ R) (u : ℂ) (hu : ‖u‖ ≤ ρ) : ‖ratioC W z R m y u‖ ≤ M^R := by
    change ‖N W z m y R u / D W z R u‖ ≤ _
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) (one_le_two.trans (hd u hu R hr))).trans
      (hb R hr u (hu.trans hρ'))
  obtain ⟨r,g,hr,hr',ht⟩ := analytic_limit hρ hM (f:=fun R => ratioC W z R m y)
    ha hc (fun _ _ _ hn => ratio_jet hW hw z hy hn)
  refine ⟨ball 0 r,g,isOpen_ball,mem_ball_self hr,?_,?_,ht.tendstoLocallyUniformlyOn⟩
  · have hu : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝 0) (𝓝 0) := by
      simpa using Complex.continuous_ofReal.tendsto (0:ℝ)
    filter_upwards [hu.eventually (ball_mem_nhds (0:ℂ) hr)] with b hb
    have he := (ht.tendstoLocallyUniformlyOn.tendsto_at hb).congr
      (f₂:=fun R => Chain.ratio (model W) z R (m+1) y b)
      (fun R => (ratio_real W z R m y b).symm)
    rw [Z,ite_eq_right (Nat.succ_ne_zero _),he.limUnder_eq]
  filter_upwards [eventually_ge_atTop 2] with R hR u hu
  rw [mem_ball,dist_zero_right] at hu
  exact hn R hR u (hu.le.trans hr')

theorem thermal_series (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ)
    (hy : Good W (m+1) y) (S : Finset (Fin n)) :
    iteratedDeriv S.card (fun b => Z W z b (m+1) y) 0 =
      (matrixCoefficients hW hw z n).q (m+1) y S / (gFactor W (m+1) y)^n := by
  refine tendsto_nhds_unique ((uniform_zero hW hw z hy).limit S.card) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop S.card] with r hr
  exact (Grid.finite hW hw z hy S hr).symm

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.D_lower
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.uniform_zero
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.thermal_series
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
