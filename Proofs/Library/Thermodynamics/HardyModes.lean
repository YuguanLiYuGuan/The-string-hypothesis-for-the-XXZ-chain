import XXZ.PhaseFourHardyLoop
/-! The coefficient maps on the vector-valued Fourier space. -/
noncomputable section
open MeasureTheory Filter AddCircle
open scoped ENNReal Real ComplexConjugate InnerProductSpace
namespace XXZ.Step65.Hardy
local notation "T" => AddCircle (2*π)
local notation "μ" => (@haarAddCircle (2*π) inferInstance)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "Op" => E →L[ℂ] E
local notation "⟪" x ", " y "⟫" => inner ℂ x y


def wave (k : ℤ) : C(T, Op) := ⟨fun t => fourier k t • 1, by fun_prop⟩

def shift (k : ℤ) : Loop E →L[ℂ] Loop E := times (wave k)

theorem shift_ae (k : ℤ) (f : Loop E) :
    ⇑(shift k f) =ᵐ[μ] fun t => fourier k t • f t := applied (wave k) f

theorem shift_le (k : ℤ) : ‖shift (E:=E) k‖ ≤ 1 := by
  apply times_norm _ zero_le_one
  intro t
  change ‖fourier k t • (1:Op)‖ ≤ 1
  rw [norm_smul,fourier_apply,Circle.norm_coe,one_mul]
  exact ContinuousLinearMap.norm_id_le

theorem shift_add (k j : ℤ) (f : Loop E) : shift k (shift j f) = shift (k+j) f := by
  apply Lp.ext
  filter_upwards [shift_ae k (shift j f),shift_ae j f,shift_ae (k+j) f] with t h h' h''
  rw [h,h',h'',fourier_add,mul_smul]

theorem shift_zero (f : Loop E) : shift 0 f = f := by
  apply Lp.ext
  filter_upwards [shift_ae 0 f] with t h
  rw [h,fourier_zero,one_smul]

def mode (k : ℤ) : E →L[ℂ] Loop E :=
  (shift k).comp ((ContinuousMap.toLp 2 μ ℂ).comp (ContinuousLinearMap.const (R:=ℂ) (M:=E) (α:=T)))

theorem mode_ae (k : ℤ) (v : E) :
    ⇑(mode k v) =ᵐ[μ] fun t => fourier k t • v := by
  let x : C(T,E) := ContinuousMap.const T v
  filter_upwards [shift_ae k (ContinuousMap.toLp 2 μ ℂ x), ContinuousMap.coeFn_toLp (p:=2) μ
    (𝕜:=ℂ) x] with t h h'
  change shift k (ContinuousMap.toLp 2 μ ℂ x) t = _
  rw [h,h']
  rfl

variable [CompleteSpace E]

def coef (k : ℤ) : Loop E →L[ℂ] E := ContinuousLinearMap.adjoint (mode k)

theorem coef_inner (k : ℤ) (v : E) (x : Loop E) :
    ⟪v,coef k x⟫ = ⟪mode k v,x⟫ := ContinuousLinearMap.adjoint_inner_right _ _ _

theorem coef_eq (k : ℤ) (x : Loop E) : coef k x = fourierCoeff x k := by
  apply ext_inner_left ℂ
  intro v
  have hi := (Lp.memLp x).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  rw [coef_inner,MeasureTheory.L2.inner_def,fourierCoeff,←integral_inner (hi.fourier_smul _)]
  apply integral_congr_ae
  filter_upwards [mode_ae k v] with t h
  rw [h,inner_smul_left,inner_smul_right,fourier_neg]

theorem shift_coef (j k : ℤ) (x : Loop E) : coef k (shift j x) = coef (k-j) x := by
  rw [coef_eq,coef_eq,fourierCoeff,fourierCoeff]
  apply integral_congr_ae
  filter_upwards [shift_ae j x] with t h
  rw [h,←mul_smul,←fourier_add,show -k+j= -(k-j) by omega]

theorem coef_mode (k j : ℤ) (v : E) : coef k (mode j v) = if k = j then v else 0 := by
  rw [coef_eq,fourierCoeff]
  have he : (fun t => fourier (-k) t • (mode j v) t) =ᵐ[μ] fun t => fourier (-(k-j)) t • v := by
    filter_upwards [mode_ae j v] with t h
    rw [h,←mul_smul,←fourier_add,show -k+j= -(k-j) by omega]
  rw [integral_congr_ae he]
  change fourierCoeff (fun _ : T => v) (k-j) = _
  rw [fourierCoeff_const]
  by_cases h : k=j <;> simp [sub_eq_zero,h]

end XXZ.Step65.Hardy
end
