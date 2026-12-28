import StringsIX.SelectPartition
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Weak convergence of finite measures on a compact source gives
norm convergence of integrals of a continuous Banach-valued kernel. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set
open scoped Topology
set_option maxHeartbeats 1000000

variable {X E : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [MeasurableSpace X] [BorelSpace X] [CompleteSpace E]
  {μ : ℕ → FiniteMeasure X} {ν : FiniteMeasure X}

omit [CompactSpace X] [T2Space X] in
theorem mass_limit (hw : Tendsto μ atTop (𝓝 ν)) :
    Tendsto (fun n => (μ n : Measure X).real univ) atTop (𝓝 ((ν : Measure X).real univ)) := by
  change Tendsto (fun n => ((μ n).mass : ℝ)) atTop (𝓝 (ν.mass : ℝ))
  exact NNReal.tendsto_coe.mpr hw.mass

omit [CompleteSpace E] [T2Space X] in
theorem approximation_error (m : FiniteMeasure X) {F G : X → E}
    (hF : Continuous F) (hG : Continuous G) {δ : ℝ} (h : ∀ x, ‖F x - G x‖ ≤ δ) :
    dist (∫ x, F x ∂(m : Measure X)) (∫ x, G x ∂(m : Measure X)) ≤
      δ * (m : Measure X).real univ := by
  rw [dist_eq_norm,← integral_sub (hF.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (hG.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ h)

omit [T2Space X] in
theorem approximation_limit (hw : Tendsto μ atTop (𝓝 ν))
    {ι : Type} [Fintype ι] (v : ι → E) (φ : ι → X → ℝ) (hφ : ∀ i, Continuous (φ i)) :
    Tendsto (fun n => ∫ x, ∑ i, φ i x • v i ∂(μ n : Measure X)) atTop
      (𝓝 (∫ x, ∑ i, φ i x • v i ∂(ν : Measure X))) := by
  have eq (m : FiniteMeasure X) :
      (∫ x, ∑ i, φ i x • v i ∂(m : Measure X)) =
        ∑ i, (∫ x, φ i x ∂(m : Measure X)) • v i := by
    rw [integral_finsetSum Finset.univ (f := fun i x => φ i x • v i)
      (fun i _ => ((hφ i).smul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
    simp_rw [integral_smul_const]
  simp_rw [eq]
  refine tendsto_finsetSum _ fun i _ => ?_
  have hi := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hw
    (BoundedContinuousFunction.mkOfCompact ⟨φ i,hφ i⟩)
  exact hi.smul tendsto_const_nhds

theorem kernel_limit (hw : Tendsto μ atTop (𝓝 ν)) {F : X → E} (hF : Continuous F) :
    Tendsto (fun n => ∫ x, F x ∂(μ n : Measure X)) atTop (𝓝 (∫ x, F x ∂(ν : Measure X))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let C := (ν : Measure X).real univ + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos measureReal_nonneg one_pos
  have hν : (ν : Measure X).real univ < C := lt_add_one _
  have hμ := (mass_limit hw).eventually_lt_const hν
  let δ := ε / (4*C)
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hC)
  have he : δ*C = ε/4 := by unfold δ; field_simp
  obtain ⟨s,φ,hφ,h⟩ := approximate_kernel hF hδ
  let G := fun x => ∑ i, φ i x • F i
  have hG : Continuous G := continuous_finsetSum _ fun i _ => (hφ i).smul continuous_const
  have ha := approximation_limit hw (fun i : s => F i) φ hφ
  have hb (m : FiniteMeasure X) (hm : (m : Measure X).real univ < C) :
      dist (∫ x, F x ∂(m : Measure X)) (∫ x, G x ∂(m : Measure X)) ≤ ε/4 :=
    (approximation_error m hF hG h).trans
      ((mul_le_mul_of_nonneg_left hm.le hδ.le).trans_eq he)
  filter_upwards [hμ, Metric.tendsto_nhds.mp ha (ε/2) (half_pos hε)] with n hn hg
  refine (dist_triangle4 _ (∫ x, G x ∂(μ n : Measure X)) (∫ x, G x ∂(ν : Measure X)) _).trans_lt ?_
  change dist (∫ x, G x ∂(μ n : Measure X)) (∫ x, G x ∂(ν : Measure X)) < ε/2 at hg
  have hv := hb ν hν
  rw [dist_comm] at hv
  linarith [hb (μ n) hn]

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.mass_limit
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.approximation_error
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.approximation_limit
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.kernel_limit
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
