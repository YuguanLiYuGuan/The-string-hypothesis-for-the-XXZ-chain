import Mathlib.Topology.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Uniform approximation of a continuous vector-valued kernel on
a compact source by a partition of unity in the source variable. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set
open scoped Topology
set_option maxHeartbeats 1000000

variable {X E : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]


theorem approximate_kernel {F : X → E} (hF : Continuous F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset X) (φ : s → X → ℝ), (∀ i, Continuous (φ i)) ∧
      ∀ x, ‖F x - ∑ i, φ i x • F i‖ ≤ ε := by
  classical
  let U : X → Set X := fun y => {x | ‖F x - F y‖ < ε}
  have ho : ∀ i, IsOpen (U i) := fun i =>
    isOpen_lt (hF.sub (continuous_const (y := F i))).norm continuous_const
  have hu : univ ⊆ ⋃ y, U y := fun x _ =>
    mem_iUnion.mpr ⟨x,by simpa [U] using hε⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho hu
  have hV : univ ⊆ ⋃ i : s, U i := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨his,hxi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,his⟩,hxi⟩
  obtain ⟨φ,hφ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : s => U i) (fun i => ho i) hV
  refine ⟨s,fun i => φ i,fun i => (φ i).continuous,?_⟩
  intro x
  have he : ∑ i, φ i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using φ.sum_eq_one (mem_univ x)
  calc
    ‖F x - ∑ i, φ i x • F i‖ = ‖∑ i, φ i x • (F x - F i)‖ := by
      simp_rw [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,he,one_smul]
    _ ≤ ∑ i, ‖φ i x • (F x - F i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, φ i x * ε := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : φ i x = 0
      · simp [hi]
      have hx : ‖F x - F i‖ < ε := hφ i (subset_closure
        (show x ∈ Function.support (φ i) from hi))
      rw [norm_smul,Real.norm_of_nonneg (φ.nonneg i x)]
      exact mul_le_mul_of_nonneg_left hx.le (φ.nonneg i x)
    _ = ε := by rw [← Finset.sum_mul,he,one_mul]

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.approximate_kernel
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
