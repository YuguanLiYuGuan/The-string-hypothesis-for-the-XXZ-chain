import XXZ.PhaseThreeNormal
import XXZ.PhaseThreeGeneratingCLT

/-! Step 61 arithmetic §2. Once the stated finite fibres are supplied,
no limit or tail bound on their cardinalities is assumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace XXZ.PhaseThreeCount.Fibres

theorem level_normal {s : ℕ} (hs : 0 < s) (D : ∀ n, Fibres n s) :
    Tendsto (fun n => (D n).centeredLaw) atTop
      (𝓝 (⟨gaussianReal 0 (variance s),inferInstance⟩ : ProbabilityMeasure ℝ)) :=
  normal_of_characteristic hs D (char_limit hs D)

end XXZ.PhaseThreeCount.Fibres

