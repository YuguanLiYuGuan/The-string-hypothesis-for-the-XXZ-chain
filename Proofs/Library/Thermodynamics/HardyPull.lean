import XXZ.PhaseFourHardyModes
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Reflection and translation of loops. -/
noncomputable section
open MeasureTheory Filter AddCircle
open scoped ENNReal Real ComplexConjugate InnerProductSpace
namespace XXZ.Step65.Hardy
local notation "T" => AddCircle (2*π)
local notation "μ" => (@haarAddCircle (2*π) inferInstance)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "Op" => E →L[ℂ] E
local notation "⟪" x ", " y "⟫" => inner ℂ x y


def pull {φ : T → T} (h : MeasurePreserving φ μ μ) : Loop E →L[ℂ] Loop E :=
  (Lp.compMeasurePreservingₗᵢ ℂ φ h).toContinuousLinearMap

theorem pull_ae {φ : T → T} (h : MeasurePreserving φ μ μ) (x : Loop E) :
    ∀ᵐ t ∂μ, pull h x t = x (φ t) := Lp.coeFn_compMeasurePreserving x h

theorem pull_left {φ ψ : T → T} (h : MeasurePreserving φ μ μ)
    (h' : MeasurePreserving ψ μ μ) (hi : Function.LeftInverse ψ φ) (x : Loop E) :
    pull h (pull h' x) = x := by
  apply Lp.ext
  filter_upwards [pull_ae h (pull h' x), h.quasiMeasurePreserving.ae (pull_ae h' x)] with t ht ht'
  exact ht.trans (ht'.trans (congrArg x (hi t)))

theorem inner_pull {φ ψ : T → T} (h : MeasurePreserving φ μ μ)
    (h' : MeasurePreserving ψ μ μ) (hi : Function.LeftInverse ψ φ) (x y : Loop E) :
    ⟪x,pull h y⟫ = ⟪pull h' x,y⟫ := by
  have hm := (Lp.compMeasurePreservingₗᵢ ℂ φ h).inner_map_map (pull h' x) y
  exact (show ⟪x,pull h y⟫ = ⟪pull h' x,y⟫ by
    conv => lhs; lhs; rw [← pull_left h h' hi x]
    exact hm)

def flip : Loop E →L[ℂ] Loop E := pull (Measure.measurePreserving_neg μ)
def rot (a : T) : Loop E →L[ℂ] Loop E := pull (measurePreserving_add_right μ a)

theorem flip_ae (x : Loop E) : ∀ᵐ t ∂μ, flip x t = x (-t) := pull_ae _ _
theorem rot_ae (a : T) (x : Loop E) : ∀ᵐ t ∂μ, rot a x t = x (t+a) := pull_ae _ _
theorem flip_flip (x : Loop E) : flip (flip x) = x := pull_left _ _ neg_neg _
theorem inner_flip (x y : Loop E) : ⟪x,flip y⟫ = ⟪flip x,y⟫ :=
  inner_pull _ _ neg_neg x y

theorem rot_neg (a : T) (x : Loop E) : rot a (rot (-a) x) = x :=
  pull_left _ _ (fun t => add_neg_cancel_right t a) _

theorem inner_rot (a : T) (x y : Loop E) : ⟪x,rot a y⟫ = ⟪rot (-a) x,y⟫ :=
  inner_pull _ _ (fun t => add_neg_cancel_right t a) _ _

theorem fourier_neg_arg (k : ℤ) (t : T) : fourier k (-t) = fourier (-k) t := by
  rw [fourier_apply,fourier_apply,smul_neg,neg_smul]

theorem fourier_add_arg (k : ℤ) (t a : T) :
    fourier k (t+a) = fourier k t * fourier k a := by
  rw [fourier_apply,fourier_apply,fourier_apply,smul_add,toCircle_add,Circle.coe_mul]

theorem flip_mode (k : ℤ) (v : E) : flip (mode k v) = mode (-k) v := by
  apply Lp.ext
  filter_upwards [flip_ae (mode k v), mode_ae (-k) v,
    (Measure.measurePreserving_neg μ).quasiMeasurePreserving.ae (mode_ae k v)] with t h h' h''
  exact h.trans (h''.trans (by rw [h',fourier_neg_arg]))

theorem rot_mode (k : ℤ) (a : T) (v : E) : rot a (mode k v) = fourier k a • mode k v := by
  apply Lp.ext
  filter_upwards [rot_ae a (mode k v),mode_ae k v,Lp.coeFn_smul (fourier k a) (mode k v),
    (measurePreserving_add_right μ a).quasiMeasurePreserving.ae (mode_ae k v)] with t h h' he h''
  rw [h,he,Pi.smul_apply,h']
  exact h''.trans (by rw [fourier_add_arg,mul_comm,mul_smul])

variable [CompleteSpace E]

theorem coef_flip (k : ℤ) (x : Loop E) : coef k (flip x) = coef (-k) x := by
  apply ext_inner_left ℂ
  intro v
  rw [coef_inner,inner_flip,flip_mode,coef_inner]

theorem coef_rot (k : ℤ) (a : T) (x : Loop E) : coef k (rot a x) = fourier k a • coef k x := by
  apply ext_inner_left ℂ
  intro v
  rw [coef_inner,inner_rot,rot_mode,inner_smul_left,fourier_neg_arg,fourier_neg,starRingEnd_self_apply,
    inner_smul_right,coef_inner]

end XXZ.Step65.Hardy
end
