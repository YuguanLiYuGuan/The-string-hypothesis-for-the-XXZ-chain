import XXZ.PhaseFourHardyAverage
import XXZ.PhaseFourHardySpan

/-! Analytic multipliers preserve the nonnegative modes and act by
their central value on the quotient by the positive modes. -/
noncomputable section
open MeasureTheory Filter AddCircle
open scoped ENNReal Real ComplexConjugate InnerProductSpace
namespace XXZ.Step65.Hardy
local notation "T" => AddCircle (2*π)
local notation "μ" => (@haarAddCircle (2*π) inferInstance)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E
local notation "⟪" x ", " y "⟫" => inner ℂ x y

open Metric
variable {R : ℝ}
def symbol (hR : 0 < R) {A : ℂ → Op} (ha : AnalyticOnNhd ℂ A (closedBall 0 R)) :
    C(T,Op) := ⟨fun t => A (z R t),
  ha.continuousOn.comp_continuous (show Continuous (z R) by unfold z; fun_prop) (z_mem hR)⟩

variable {ι : Type} [Fintype ι]
local notation "F" => EuclideanSpace ℂ ι



theorem pos_times (hR : 0 < R) {A : ℂ → F →L[ℂ] F} (ha : AnalyticOnNhd ℂ A (closedBall 0 R)) {x : Loop F} (hx : x ∈ positive) :
    times (symbol hR ha) x ∈ positive := by
  let S := Submodule.comap (times (symbol hR ha)).toLinearMap positive
  have hc : IsClosed (S : Set (Loop F)) := closed_positive.preimage (times (symbol hR ha)).continuous
  refine positive_le hc ?_ hx
  intro j hj v
  change times (symbol hR ha) (mode j v) ∈ positive
  rw [mem_positive]
  intro k hk
  rw [test_mode hR ha (U:=symbol hR ha) (fun t => rfl) v (hk.le.trans hj),ite_eq_right (by omega)]

theorem const_times (hR : 0 < R) {A : ℂ → F →L[ℂ] F} (ha : AnalyticOnNhd ℂ A (closedBall 0 R)) {x : Loop F} (hx : x ∈ positive) :
    coef 0 (times (symbol hR ha) x) = A 0 (coef 0 x) := by
  let S := ((coef 0).comp (times (symbol hR ha))) - (A 0).comp (coef 0)
  change (coef 0).comp (times (symbol hR ha)) x = (A 0).comp (coef 0) x
  rw [← sub_eq_zero]
  refine positive_le S.isClosed_ker ?_ hx
  intro j hj v
  change coef 0 (times (symbol hR ha) (mode j v)) - A 0 (coef 0 (mode j v)) = 0
  rw [test_mode hR ha (U:=symbol hR ha) (fun t => rfl) v hj,coef_mode]
  split <;> simp

end XXZ.Step65.Hardy
end
