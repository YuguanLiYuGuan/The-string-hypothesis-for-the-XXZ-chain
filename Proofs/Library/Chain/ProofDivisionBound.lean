import ProofDivisionScalar
import Bridge.CluMean
import StringsIX.MuIXBound
import StringsIX.SpinImpExp

/-! Estimates in the actual normalized Gibbs trace on the physical spins. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Division
open Matrix Finset Product Gibbs Gibbs.Bond Gibbs.Centered Metric
open Distinct.ColumnTrace.Charge.Grid
open scoped Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 1200000
variable {L : ℕ} {J K A P : Physical L} {M T ε : ℝ}

theorem exp_difference (X : Physical L) :
    ‖NormedSpace.exp X - 1‖ ≤ Real.exp ‖X‖ - 1 := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ, NormedSpace.exp_eq_tsum ℝ]
  have h := NormedSpace.norm_expSeries_summable' (𝕂:=ℝ) X
  have h' := NormedSpace.expSeries_summable' (𝕂:=ℝ) ‖X‖
  dsimp only
  rw [h.of_norm.tsum_eq_zero_add, h'.tsum_eq_zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_left]
  have s := (summable_nat_add_iff 1).mpr h
  refine (norm_tsum_le_tsum_norm s).trans (s.tsum_le_tsum ?_ ((summable_nat_add_iff 1).mpr h'))
  intro j
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le X _) (by positivity)

/-- At zero temperature displacement the reference state is fixed.
The insertion X is the differentiated row, the row, or the identity. -/
def amp (K J X : Physical L) (t : ℂ) := mean K (NormedSpace.exp (t • J) * X)

theorem amp_diff (K J X : Physical L) : Differentiable ℂ (amp K J X) := by
  let T := (Matrix.traceLinearMap (Fin L → Bool) ℂ ℂ).toContinuousLinearMap
  have hex : Differentiable ℂ (fun t : ℂ => NormedSpace.exp (t • J)) :=
    fun t => (hasDerivAt_exp_smul_const J t).differentiableAt
  have hm : Differentiable ℂ (fun t : ℂ => state K * (NormedSpace.exp (t • J) * X)) :=
    (hex.mul_const X).const_mul (state K)
  exact T.differentiable.comp hm

theorem amp_sub (K J X Y : Physical L) (t : ℂ) :
    amp K J X t - amp K J Y t = amp K J (X-Y) t := by
  rw [amp, amp, amp, mul_sub, Clu.mean_sub]

theorem exp_small {t : ℂ} (hM : 0 < M) (hL : 0 < L) (hJ : ‖J‖ ≤ M * L)
    (ht : t ∈ ball (0:ℂ) (Real.log (5/4)/(M*L))) :
    ‖NormedSpace.exp (t • J)‖ ≤ 2 ∧ ‖NormedSpace.exp (t • J) - 1‖ ≤ 1/4 := by
  rw [mem_ball, dist_zero_right, lt_div_iff₀ (by positivity : 0 < M*L)] at ht
  have he : Real.exp ‖t • J‖ ≤ 5/4 := by
    rw [norm_smul, ← Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 5/4)]
    exact (mul_le_mul_of_nonneg_left hJ (norm_nonneg t)).trans ht.le
  exact ⟨(exp_operator_bound _).trans (by linarith), (exp_difference _).trans (by linarith)⟩

theorem amp_est {H : Product.State} (hK : IsSelfAdjoint (H L))
    (hM : 0 < M) (hL : 0 < L) (hJ : ‖J‖ ≤ M * L) (hA : ‖A‖ ≤ T)
    (hP : freeNorm (root H) (P - 1) ≤ ε) (hε : ε ≤ 1/8) :
    ImpZ.Hol (changed (amp (H L) J A) (amp (H L) J 1) (amp (H L) J P))
      0 (Real.log (5/4)/(M*L)) (16*T*ε) := by
  refine change_hol hε (amp_diff _ _ _) (amp_diff _ _ _) (amp_diff _ _ _) fun t ht => ?_
  obtain ⟨hx,hy⟩ := exp_small hM hL hJ ht
  refine ⟨(Clu.mean_norm hK _).trans ((norm_mul_le _ _).trans
    (mul_le_mul hx hA (norm_nonneg _) (by norm_num))),?_,?_⟩
  · have hu : mean (H L) 1 = 1 := by rw [mean, mul_one, mean_one hK]
    rw [amp, mul_one, ← hu, ← Clu.mean_sub]
    exact (Clu.mean_norm hK _).trans hy
  · rw [amp_sub]
    exact (mean_le_freeNorm hK _).trans
      ((StringsIX.TraceLimit.left_norm H L _ _).trans (mul_le_mul hx hP (Real.sqrt_nonneg _) (by norm_num)))

end XXZ.AnnalsGibbs.TBA.Bridge.Division
end
