import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import XXZ.PhaseFourHardyPull
import XXZ.PhaseFourHardyAverage

/-! Shift and reflection on the parameter circle. -/
noncomputable section
open MeasureTheory Filter AddCircle
open scoped ENNReal Real ComplexConjugate InnerProductSpace
namespace XXZ.Step65.Hardy
local notation "T" => AddCircle (2*π)
local notation "μ" => (@haarAddCircle (2*π) inferInstance)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E
local notation "⟪" x ", " y "⟫" => inner ℂ x y


theorem shift_adj (k : ℤ) :
    star (shift (E:=E) k) = shift (-k) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right,MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [shift_ae k y,shift_ae (-k) x] with t h h'
  rw [h,h',inner_smul_right,inner_smul_left,fourier_neg]

omit [CompleteSpace E] in
theorem shift_mul (k : ℤ) (A : C(T, Op)) (x : Loop E) :
    times A (shift k x) = shift k (times A x) := by
  apply Lp.ext
  filter_upwards [shift_ae k x,applied A x,shift_ae k (times A x),applied A (shift k x)]
    with t h h' g g'
  rw [g',g,h,h',map_smul]

omit [CompleteSpace E] in
theorem shift_flip (k : ℤ) (x : Loop E) :
    flip (shift k x) = shift (-k) (flip x) := by
  apply Lp.ext
  filter_upwards [flip_ae x,shift_ae (-k) (flip x),flip_ae (shift k x),
      (Measure.measurePreserving_neg μ).quasiMeasurePreserving.ae (shift_ae k x)] with t h h' g g'
  rw [h',h,g,g',fourier_neg_arg]

omit [CompleteSpace E] in
theorem shift_rot (k : ℤ) (a : T) (x : Loop E) :
    rot a (shift k x) = fourier k a • shift k (rot a x) := by
  apply Lp.ext
  filter_upwards [rot_ae a x,shift_ae k (rot a x),rot_ae a (shift k x),
      (measurePreserving_add_right μ a).quasiMeasurePreserving.ae (shift_ae k x),
      Lp.coeFn_smul (fourier k a) (shift k (rot a x))] with t h h' g g' hf
  rw [hf,Pi.smul_apply,h',h,g,g',fourier_add_arg,mul_comm,mul_smul]

theorem z_neg (R : ℝ) (t : T) : z R (-t) = conj (z R t) := by
  rw [z,z,fourier_neg_arg,fourier_neg,map_mul,Complex.conj_ofReal]

theorem z_add (R : ℝ) (t a : T) : z R (t+a) = fourier 1 a * z R t := by
  rw [z,z,fourier_add_arg]
  ring

theorem pow_fourier (k : ℕ) (a : T) :
    fourier 1 a ^ k = fourier k a := by
  simpa [z] using z_pow zero_lt_one k a

theorem add_fourier (k : ℕ) (a : T) :
    fourier 1 (k • a) = fourier k a := by
  rw [fourier_one,fourier_apply,natCast_zsmul]

theorem period {a : T} {d : ℕ} (ha : IsPrimitiveRoot (fourier 1 a) d) : d • a = 0 := by
  apply injective_toCircle (by positivity)
  apply Subtype.ext
  rw [← fourier_one,add_fourier,← pow_fourier,ha.pow_eq_one,fourier_zero']

end XXZ.Step65.Hardy
end
