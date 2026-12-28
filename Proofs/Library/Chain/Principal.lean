import KR.Lp
import Positive
import Square

/-! Real and complex radii for the actual one-step operator. No
accessibility or trace assumption is used for the existence assertion. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace XXZ.AnnalsGibbs.Original

open RealPart

def lambda (b Δ z : ℝ) := gelfandRadius (realStep b Δ z)

theorem radius_lower (b Δ z : ℝ) :
    max 1 (Real.exp z) ≤ lambda b Δ z := by
  have h (n : Bool) := Lp.le_gelfandRadius_of_smul_le
    (step_pos b Δ z) (deltaPath_pos n) (deltaPath_ne n)
    (Real.exp_pos _).le (loop_lower b Δ z n)
  exact max_le (by simpa [lambda] using h false) (by simpa [lambda] using h true)

theorem lambda_pos (b Δ z : ℝ) : 0 < lambda b Δ z :=
  lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (radius_lower _ _ _)

theorem radius_complex (b Δ z : ℝ) :
    spectralRadius ℂ (oneStep b Δ z) = ENNReal.ofReal (lambda b Δ z) :=
  RealPart.spectralRadius_eq (step_real b Δ z)

theorem principal_real (b Δ z : ℝ) :
    (∃ u : RSpace, 0 ≤ u ∧ u ≠ 0 ∧ realStep b Δ z u = lambda b Δ z • u) ∧
    (∃ φ : StrongDual ℝ RSpace, φ ≠ 0 ∧ (∀ f, 0 ≤ f → 0 ≤ φ f) ∧
      φ.comp (realStep b Δ z) = lambda b Δ z • φ) ∧
    spectralRadius ℝ (realStep b Δ z) = ENNReal.ofReal (lambda b Δ z) := by
  have hc := RealPart.compact_sq (step_real b Δ z) (compact_oneStep_sq b Δ z)
  obtain ⟨_,_,hu,hφ,_,he⟩ := Lp.exists_eigenvector_dual_of_compact_sq hc
    (step_pos b Δ z) (deltaPath_pos false) (deltaPath_ne false)
    (Real.exp_pos _) (loop_lower b Δ z false)
  exact ⟨hu,hφ,he⟩

theorem principal_complex (b Δ z : ℝ) :
    (∃ u : H, u ≠ 0 ∧ oneStep b Δ z u = (lambda b Δ z : ℂ) • u) ∧
    (∃ φ : StrongDual ℂ H, φ ≠ 0 ∧ ∀ f,
      φ (oneStep b Δ z f) = (lambda b Δ z : ℂ) * φ f) := by
  obtain ⟨⟨u,_,hu,he⟩,⟨φ,hφ,_,hd⟩,_⟩ := principal_real b Δ z
  have hv := RealPart.eigenvector (r := lambda b Δ z) (f := u) (step_real b Δ z)
    ⟨Module.End.mem_eigenspace_iff.mpr he, hu⟩
  exact ⟨⟨_,hv.2,hv.apply_eq_smul⟩,
    ⟨_,extend_ne_zero hφ,fun f => DFunLike.congr_fun (dual_eigen (step_real b Δ z) hd) f⟩⟩

end XXZ.AnnalsGibbs.Original
