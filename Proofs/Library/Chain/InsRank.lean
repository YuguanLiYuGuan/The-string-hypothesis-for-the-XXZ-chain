import LocalDenominator
import StringsIX.ClusterIXDenominator
import StringsIX.ClusterIXBoundary

/-! thermal/03_gibbs.tex, lines 127–145. Uniform control of the normalized
transfer at the two free ends, for all lengths including one site.
The proofs of Cluster.Family.approximation and Cluster.Family.bounds in
the pinned StringsIX sources use Mathlib's Gelfand formula and
norm_pow_le_mul_pow_of_gelfandRadius_lt (mathlib4 v4.36.0, Apache-2.0,
fc4f59e577feb1a4956671bc04ac18aaaf8cd842). -/

noncomputable section
namespace XXZ.AnnalsGibbs.Original
open Filter Gibbs Gibbs.Bond Gibbs.Centered.Cluster
open scoped Topology
set_option maxHeartbeats 950000

namespace Insertion
variable {b Δ z : ℝ} {t : Params → ℂ} {P : Params → H →L[ℂ] H}

/-- There are n transfers in a chain of n+1 sites. -/
def transfer (Δ : ℝ) (t : Params → ℂ) (P : Params → H →L[ℂ] H) (w : Params) :
    Transfer H := ⟨(t w)⁻¹ • pairStep Δ w, P w, pairLeft w, rightEnd⟩

theorem transfer_real (b Δ z : ℝ) (ht : t (b,z) = (lambda b Δ z : ℂ)) :
    transfer Δ t P (b,z) =
      ⟨(lambda b Δ z : ℂ)⁻¹ • oneStep b Δ z,P (b,z),leftEnd b z,rightEnd⟩ := by
  simp only [transfer,pairStep,pairLeft,ht,left_read,complexLeft_real]

theorem factor_trace (Δ : ℝ) (t : Params → ℂ) (P : Params → H →L[ℂ] H)
    (w : Params) (n : ℕ) :
    factor (transfer Δ t P w) n =
      (t w)⁻¹ ^ n * Complex.exp (w.2 * ((n+1:ℕ):ℂ) / 2) * matrixPairZ Δ (n+1) w := by
  rw [physical_pair_trace Δ (n+1) (by omega), pairTrace, Nat.add_sub_cancel,
    neg_mul, neg_div,Complex.exp_neg, factor, transfer]
  dsimp only
  rw [smul_pow,_root_.smul_apply,map_smul,smul_eq_mul]
  have he := Complex.exp_ne_zero (w.2 * ((n+1:ℕ):ℂ) / 2)
  field_simp

theorem factor_positive (b Δ z : ℝ) (ht : t (b,z) = (lambda b Δ z : ℂ)) (n : ℕ) :
    ∃ a : ℝ, 0 < a ∧ factor (transfer Δ t P (b,z)) n = (a : ℂ) := by
  refine ⟨(lambda b Δ z)⁻¹ ^ n * Real.exp (z * ((n+1:ℕ):ℝ) / 2) *
      partition (freeExponent b z Δ (n+1)),?_,?_⟩
  · have := lambda_pos b Δ z
    have := partition_pos (free_self b z Δ (n+1))
    positivity
  · rw [factor_trace,ht,matrixPairZ_partition]
    push_cast
    rfl

theorem amplitude_positive (b Δ z : ℝ) (ht : t (b,z) = (lambda b Δ z : ℂ))
    {C γ : ℝ} (h : Approximation (transfer Δ t P (b,z)) C γ) :
    ∃ a : ℝ, 0 < a ∧ amplitude (transfer Δ t P (b,z)) = (a : ℂ) := by
  let F := transfer Δ t P (b,z)
  have hr : Tendsto (fun n => (factor F n).re) atTop (𝓝 (amplitude F).re) :=
    (Complex.continuous_re.tendsto _).comp (factor_limit h)
  have hc : (amplitude F : ℂ) = ((amplitude F).re : ℂ) := by
    refine tendsto_nhds_unique (factor_limit h) (((Complex.continuous_ofReal.tendsto _).comp
      hr).congr' (.of_forall fun n => ?_))
    obtain ⟨a,_,ha⟩ := factor_positive (P:=P) b Δ z ht n
    change ((factor F n).re : ℂ) = factor F n
    rw [show factor F n = (a : ℂ) from ha,Complex.ofReal_re]
  have hp : 0 ≤ (amplitude F).re := ge_of_tendsto' hr fun n => by
    obtain ⟨a,ha,he⟩ := factor_positive (P:=P) b Δ z ht n
    rw [show factor F n = (a : ℂ) from he,Complex.ofReal_re]
    exact ha.le
  exact ⟨_, hp.lt_of_ne (fun he => h.leading (hc.trans (by rw [← he,Complex.ofReal_zero]))), hc⟩

/-- The finitely many lengths below the asymptotic threshold use
positivity of the physical partition function at the real centre. -/
theorem no_zeros (b Δ z : ℝ) :
    ∀ᶠ w in 𝓝 ((b:ℂ),(z:ℂ)), ∀ n : ℕ, matrixPairZ Δ n w ≠ 0 := by
  obtain ⟨N,hN⟩ := insertion_denominator b Δ z zero_lt_one
  have hs : ∀ᶠ w in 𝓝 ((b:ℂ),(z:ℂ)), ∀ n ∈ Finset.range N, matrixPairZ Δ n w ≠ 0 := by
    refine (eventually_all_finset _).mpr fun n _ =>
      (matrixPairZ_joint_analytic Δ n _ (Set.mem_univ _)).continuousAt.eventually_ne ?_
    rw [matrixPairZ_partition]
    exact Complex.ofReal_ne_zero.mpr (partition_pos (free_self ..)).ne'
  filter_upwards [hN,hs] with w hw hs' n
  rcases lt_or_ge n N with hn | hn
  · exact hs' n (Finset.mem_range.mpr hn)
  · exact (hw n hn).1

theorem branch_gap (h : AnalyticBranch (pairStep Δ) (b,z) (lambda b Δ z)
    (leftEnd b z) rightEnd t P) :
    ∀ᶠ w in 𝓝 ((b:ℂ),(z:ℂ)), Gap (transfer Δ t P w) ∧
      ∀ n : ℕ, factor (transfer Δ t P w) n ≠ 0 := by
  have hc : ContinuousAt (fun w => pairLeft w (P w rightEnd)) ((b:ℂ),(z:ℂ)) :=
    (analytic_pairLeft _).continuousAt.clm_apply
      (h.projection.continuousAt.clm_apply continuousAt_const)
  have hn : pairLeft (b,z) (P (b,z) rightEnd) ≠ 0 := by
    simp only [pairLeft,pairStep,left_read,complexLeft_real]
    exact h.near.self_of_nhds.2.nonzero
  filter_upwards [h.near,hc.eventually_ne hn,no_zeros b Δ z] with w hw ha hz
  exact ⟨⟨hw.2.rank,hw.2.idempotent,hw.2.left,hw.2.right,ha,hw.2.spectrum_lt⟩,
    fun n => by rw [factor_trace]; exact mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ (inv_ne_zero hw.1)) (Complex.exp_ne_zero _)) (hz _)⟩

private theorem all_lengths {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    [Nonempty ι] {V : ι → Transfer H}
    (h : Family V) (hf : ∀ w, ∀ n : ℕ, factor (V w) n ≠ 0) :
    ∃ C γ : ℝ, 1 ≤ C ∧ 0 < γ ∧ ∀ w, Estimates (V w) C γ := by
  let : Nontrivial H := ⟨⟨rightEnd,0,rightEnd_ne⟩⟩
  obtain ⟨B,γ,hB,hg,ha⟩ := h.approximation
  obtain ⟨D,hD⟩ := h.bounds hB hg ha (fun n _ w => hf w n)
  let A := Ring.inverse (h.scalar 0)
  let C := max D ‖A‖
  have hl : D ≤ C := le_max_left ..
  obtain ⟨u⟩ := ‹Nonempty ι›
  refine ⟨C,γ,(hD u).one.trans hl,hg,fun w => ?_⟩
  have hw := hD w
  refine ⟨⟨hg,hw.rank,fun n => (hw.gap n).trans
    (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le),hw.leading⟩,
    hw.one.trans hl, hw.left.trans hl, hw.right.trans hl, hw.projection.trans hl,
    fun n => (hw.powers n).trans hl,?_,hw.limit.trans hl⟩
  intro n
  rcases n.eq_zero_or_pos with rfl | hn
  · have he : A w = (factor (V w) 0)⁻¹ :=
      inverse_apply (f:=h.scalar 0) (fun s => hf s 0) w
    rw [← he]
    exact (A.norm_coe_le_norm w).trans (le_max_right ..)
  · exact (hw.normal n hn).trans hl

/-- Both the coupling and the field can vary. The inverse bound holds
also for n=0 since the left and right ends already include a site. -/
theorem branch_estimates (h : AnalyticBranch (pairStep Δ) (b,z) (lambda b Δ z)
    (leftEnd b z) rightEnd t P) :
    ∃ C γ : ℝ, 1 ≤ C ∧ 0 < γ ∧ ∀ᶠ w in 𝓝 ((b:ℂ),(z:ℂ)),
      Estimates (transfer Δ t P w) C γ ∧ ∀ n : ℕ, factor (transfer Δ t P w) n ≠ 0 := by
  let V := transfer Δ t P
  have hs : ∀ᶠ w in 𝓝 ((b:ℂ),(z:ℂ)),
      ContinuousAt (fun u => (V u).T) w ∧ ContinuousAt P w ∧
      Gap (V w) ∧ ∀ n : ℕ, factor (V w) n ≠ 0 := by
    filter_upwards [h.near, h.root.eventually_analyticAt, h.projection.eventually_analyticAt,
      branch_gap h] with w hw ht hp hg
    exact ⟨(ht.continuousAt.inv₀ hw.1).smul (analytic_pair Δ w).continuousAt,
      hp.continuousAt,hg⟩
  obtain ⟨ε,hε,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  let K := Metric.closedBall ((b:ℂ),(z:ℂ)) ε
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ ε)
  let : Nonempty K := ⟨⟨_,Metric.mem_closedBall_self hε.le⟩⟩
  have hv : Family (fun w : K => V w) := by
    refine ⟨?_,?_,?_,continuous_const,fun w => (he w.property).2.2.1⟩
    · exact continuous_iff_continuousAt.mpr fun w =>
        (he w.property).1.comp continuous_subtype_val.continuousAt
    · exact continuous_iff_continuousAt.mpr fun w =>
        (he w.property).2.1.comp continuous_subtype_val.continuousAt
    · exact continuous_iff_continuousAt.mpr fun w =>
        (analytic_pairLeft w).continuousAt.comp continuous_subtype_val.continuousAt
  obtain ⟨C,γ,hC,hg,hh⟩ := all_lengths hv (fun w => (he w.property).2.2.2)
  refine ⟨C,γ,hC,hg,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds ((b:ℂ),(z:ℂ)) hε] with w hw
  exact ⟨hh ⟨w,hw⟩,(he hw).2.2.2⟩

#print axioms factor_trace
#print axioms amplitude_positive
#print axioms no_zeros
#print axioms branch_estimates

end Insertion
end XXZ.AnnalsGibbs.Original
end
