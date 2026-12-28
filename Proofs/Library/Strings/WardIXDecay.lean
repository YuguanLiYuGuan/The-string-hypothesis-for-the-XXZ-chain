import StringsIX.WardIXInequality
import StringsIX.WardIXEnds
import StringsIX.WardIXCost

noncomputable section
namespace XXZ.StringsIX.EndSpin
open Complex Matrix Finset
open Filter hiding join
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Gibbs Gibbs.Bond Product
open XXZ.Step61.Site.Fusion.Spin.Pass
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open Centered Centered.Cluster
open scoped Matrix.Norms.L2Operator Topology
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {n k : ℕ} {b z Δ : ℝ}


theorem charged {P Q : ChainOp} {r : ℝ} (hp : Side false P)
    (hq : Side true Q) (hg : Seam.Grade P r) (hr : r ≠ 0) (b z Δ : ℝ) :
    Tendsto (fun n => mean (freeExponent b z Δ n) (P n * Q n)) atTop (𝓝 0) := by
  obtain ⟨k,hk⟩ := ends hp hq hg
  let C := 4 * pairBound b Δ
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (pairBound_nonneg ..)
  let M := ‖P k‖ * ‖Q k‖
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hq' : 0 < |r| := abs_pos.mpr hr
  let t := |r| *ε/(2*(C+1))
  have ht : 0 < t := by unfold t; positivity
  have he : 2*t*C ≤ |r| *ε := by
    unfold t
    field_simp
    nlinarith
  filter_upwards [hk,eventually_ge_atTop (4*k),
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop
      ((4*M^2)/(t*|r| *ε))))] with n hn h₀ h₁
  change _ < (n:ℝ) at h₁
  rw [div_lt_iff₀ (by positivity : 0 < t*|r| *ε)] at h₁
  have hm := finite (freeExponent b z Δ n) (fieldD n k) (P n * Q n)
      (free_self b z Δ n) (adjoint ..) ht.le
  have heq : mean (freeExponent b z Δ n) (ad (fieldD n k) (P n * Q n)) =
      ((n-2*k:ℕ):ℝ) • ((r:ℂ) • mean (freeExponent b z Δ n) (P n * Q n)) := by
    rw [hn.1,mean,mean,Matrix.mul_smul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul]
  rw [heq,norm_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)] at hm
  rw [dist_zero_right]
  by_contra! hbig
  have h₂ : (n:ℝ) ≤ 2*((n-2*k:ℕ):ℝ) := by
    exact_mod_cast (show n ≤ 2*(n-2*k) by omega)
  have h₃ : ‖P n * Q n‖^2 ≤ M^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hn.2 _
  have h₄ := mul_le_mul_of_nonneg_left (charge_cost k n b z Δ) (sq_nonneg t)
  change t^2*_ ≤ t^2*((n:ℝ)*C) at h₄
  have h₅ := mul_le_mul h₂ hbig hε.le (by positivity)
  have h₆ := mul_le_mul_of_nonneg_right h₅ (by positivity : 0 ≤ t*|r|)
  have h₇ := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ t*(n:ℝ))
  linarith only [h₁,hm,h₃,h₄,h₆,h₇]

#print axioms charged
end XXZ.StringsIX.EndSpin
end
