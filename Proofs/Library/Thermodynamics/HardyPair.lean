import XXZ.PhaseFourHardyPull
import XXZ.PhaseFourHardyInverse
import XXZ.PhaseFourHardyShift

/-! Indefinite form on the whole L² space, before imposing equivariance. -/
noncomputable section
open MeasureTheory Filter AddCircle
open scoped ENNReal Real ComplexConjugate InnerProductSpace
namespace XXZ.Step65.Hardy
local notation "T" => AddCircle (2*π)
local notation "μ" => (@haarAddCircle (2*π) inferInstance)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "Op" => E →L[ℂ] E
local notation "⟪" x ", " y "⟫" => inner ℂ x y

open Metric

def form (B : C(T,Op)) : Loop E →L[ℂ] Loop E := flip * times B
def generator (a : T) (V : C(T,Op)) : Loop E →L[ℂ] Loop E := rot (-a) * times V

theorem form_ae (B : C(T,Op)) (x : Loop E) :
    ∀ᵐ t ∂μ, form B x t = B (-t) (x (-t)) := by
  filter_upwards [flip_ae (times B x),(Measure.measurePreserving_neg μ).quasiMeasurePreserving.ae
    (applied B x)] with t h g
  exact h.trans g

theorem gen_ae (a : T) (V : C(T,Op)) (x : Loop E) :
    ∀ᵐ t ∂μ, generator a V x t = V (t-a) (x (t-a)) := by
  filter_upwards [rot_ae (-a) (times V x),
    (measurePreserving_add_right μ (-a)).quasiMeasurePreserving.ae (applied V x)] with t h g
  simpa only [sub_eq_add_neg] using! h.trans g

theorem gen_step (a : T) (V : C(T,Op)) (x : Loop E) :
    ∀ᵐ t ∂μ, generator a V x (t+a) = V t (x t) := by
  filter_upwards [(measurePreserving_add_right μ a).quasiMeasurePreserving.ae (gen_ae a V x)]
    with t h
  simpa only [add_sub_cancel_right] using h

variable [CompleteSpace E]

theorem form_self {B : C(T,Op)} (hb : ∀ t, star (B t) = B (-t)) :
    IsSelfAdjoint (form B) := by
  change star (form B) = form B
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪flip (times B y),x⟫ = _
  rw [← inner_flip,← ContinuousLinearMap.adjoint_inner_right,←ContinuousLinearMap.star_eq_adjoint,
    times_adjoint (B:=⟨fun t => B (-t),by fun_prop⟩) hb]
  congr 1
  apply Lp.ext
  filter_upwards [applied (⟨fun t => B (-t),by fun_prop⟩ : C(T,Op)) (flip x),flip_ae x,
    form_ae B x] with t h g k
  rw [h,g,k]
  rfl

theorem form_adjoint {B A : C(T,Op)} (ha : ∀ t, B t * A t = star (A (-t)) * B t) :
    form B * times A = star (times A) * form B := by
  rw [times_adjoint (B:=⟨fun t => star (A t),by fun_prop⟩) (fun _ => rfl)]
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  filter_upwards [form_ae B (times A x), (Measure.measurePreserving_neg μ).quasiMeasurePreserving.ae
      (applied A x),applied (⟨fun t => star (A t),by fun_prop⟩ : C(T,Op)) (form B x),
      form_ae B x] with t h g he hg
  refine h.trans (Eq.trans ?_ he.symm)
  rw [g,hg]
  simpa only [neg_neg,mul_apply_eq_comp] using! DFunLike.congr_fun (ha (-t)) (x (-t))

theorem form_shift (B : C(T,Op)) (k : ℤ) :
    form B * shift k = star (shift (E:=E) k) * form B := by
  rw [shift_adj]
  apply ContinuousLinearMap.ext
  intro x
  change flip (times B (shift k x)) = shift (-k) (flip (times B x))
  rw [shift_mul,shift_flip]

omit [CompleteSpace E] in
theorem flip_unit : IsUnit (flip (E:=E)) := by
  have h : flip (E:=E) * flip = 1 := ContinuousLinearMap.ext fun x => flip_flip x
  exact ⟨⟨_,_,h,h⟩,rfl⟩

end XXZ.Step65.Hardy
end
