import StringsIX.ThermoConclusion
import AnnalsGibbs.BondContinuous
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! The continuity step at the end of the easy-plane pressure
calculation, including varying temperatures and real fields. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 840000
variable {Z : Type} [TopologicalSpace Z] {b z Δ : Z → ℝ}


theorem freeLog_continuous (hb : Continuous b) (hz : Continuous z) (hΔ : Continuous Δ)
    (n : ℕ) : Continuous (fun x => freeLog (b x) (z x) (Δ x) n) := by
  let : NormedAlgebra ℚ (Physical n) := .restrictScalars ℚ ℂ _
  have he := NormedSpace.exp_continuous.comp (free_continuous hb hz hΔ n)
  let T := (Matrix.traceLinearMap (Bits n) ℝ ℂ).toContinuousLinearMap
  have hp : Continuous (fun x => partition (freeExponent (b x) (z x) (Δ x) n)) :=
    Complex.continuous_re.comp (T.continuous.comp he)
  exact hp.log fun x => (partition_pos (free_self _ _ _ n)).ne'

theorem pressure_locally (hb : Continuous b) (hz : Continuous z) (hΔ : Continuous Δ) :
    TendstoLocallyUniformly (fun n : ℕ => fun x => freeLog (b x) (z x) (Δ x) n / n)
      (fun x => pressure (b x) (Δ x) (z x)) atTop := by
  rw [tendstoLocallyUniformly_iff_filter]
  intro x
  let K := 16 * size (b x) (z x) (Δ x) + 1
  have hsize : Continuous (fun x => 16 * size (b x) (z x) (Δ x)) := by
    unfold size pairBound
    fun_prop
  have hk : ∀ᶠ y in 𝓝 x, 16 * size (b y) (z y) (Δ y) < K :=
    hsize.continuousAt.eventually_lt_const (lt_add_one _)
  have ht : Tendsto (fun n : ℕ => uniformCost K / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [Metric.tendstoUniformlyOnFilter_iff]
  intro ε hε
  refine eventually_prod_iff.mpr ⟨_,(eventually_gt_atTop 0).and (ht.eventually_lt_const hε),
    _,hk,?_⟩
  intro n hn y hy
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn.1
  have hr := (pressure_rate (b y) (Δ y) (z y) hy.le).2 n hn.1
  rw [Real.dist_eq,abs_sub_comm,div_sub' hp.ne',abs_div,abs_of_pos hp,
    mul_comm (n:ℝ)]
  exact (div_le_div_of_nonneg_right hr hp.le).trans_lt hn.2

theorem pressure_joint (hb : Continuous b) (hz : Continuous z) (hΔ : Continuous Δ) :
    Continuous (fun x => pressure (b x) (Δ x) (z x)) :=
  (pressure_locally hb hz hΔ).continuous (Eventually.frequently
    (Eventually.of_forall fun n => (freeLog_continuous hb hz hΔ n).div_const _))

#print axioms pressure_joint
end XXZ.AnnalsGibbs.Gibbs.Bond
end
