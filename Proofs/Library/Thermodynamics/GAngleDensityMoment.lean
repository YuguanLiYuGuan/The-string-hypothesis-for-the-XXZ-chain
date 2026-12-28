import XXZ.PhaseFourGAngleKernelMoment
import XXZ.PhaseFourGAngleKernelBound
import XXZ.PhaseFourGAngleTerminal

/-! Compute the first absolute moments of the ordinary and terminal densities
from the H already used in the Euclidean sum. -/
noncomputable section
open Real MeasureTheory Set Filter
namespace XXZ.Step70.Angles

theorem integrable_abs_exp : Integrable (fun x : ℝ => |x| * exp (-|x|)) := by
  have h : (∫ x : ℝ, |x| * exp (-|x|)) = 2 := by
    rw [integral_comp_abs (f := fun x => x * exp (-x))]
    have he := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1) (by norm_num) (by norm_num)
    rw [show (2:ℝ)-1 = 1 by norm_num,rpow_two,Gamma_two] at he
    simpa using congrArg (fun z : ℝ => 2*z) he
  by_contra hn
  rw [integral_undef hn] at h
  norm_num at h

theorem densityKernel_abs_integrable {A : ℝ} (hA : |A| < 1) :
    Integrable (fun x => |x| * densityKernel A x) := by
  have hR : |A| ∈ Ico (0:ℝ) 1 := ⟨abs_nonneg _,hA⟩
  refine (integrable_abs_exp.const_mul (densityBound |A| * |A|)).mono'
    (by unfold densityKernel; fun_prop) ?_
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_abs,mul_left_comm (densityBound |A| * |A|)]
  exact mul_le_mul_of_nonneg_left (densityKernel_bound hR le_rfl x) (abs_nonneg _)

def kernelMomentH (A : ℝ) :=
  -2 * (H ((1-A)/2) + (1-A)*log (2*sin (π*((1-A)/2))))

theorem densityKernel_moment_H {A : ℝ} (hA : |A| < 1) :
    (∫ x, |x| * densityKernel A x) = kernelMomentH A := by
  obtain ⟨hl,hr⟩ := abs_lt.mp hA
  rw [kernelMomentH,H_densityKernel (show (1-A)/2 ∈ Ico (0:ℝ) 1 from ⟨by linarith,by linarith⟩),
    show 1-2*((1-A)/2) = A by ring]
  ring

theorem stringDensity_moment_H (u v : ℕ) {A B : ℝ} (hA : A < 1) (hB : 0 < B) (h : B < A) :
    (∫ x, |x| * stringDensity u v A B x) = 2 * (v:ℝ) / ((u:ℝ)+v) *
      (kernelMomentH A / u - kernelMomentH (A-2*B) / ((u:ℝ)+2*v)) := by
  have ha : |A| < 1 := by rwa [abs_of_pos (hB.trans h)]
  have hc : |A-2*B| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have he (x : ℝ) : |x| * stringDensity u v A B x =
      2 * (v:ℝ) / ((u:ℝ)+v) *
        (|x| * densityKernel A x / u - |x| * densityKernel (A-2*B) x / ((u:ℝ)+2*v)) := by
    rw [stringDensity,mul_left_comm,mul_sub,← mul_div_assoc,← mul_div_assoc]
  simp_rw [he]
  rw [integral_const_mul,integral_sub ((densityKernel_abs_integrable ha).div_const _)
    ((densityKernel_abs_integrable hc).div_const _),integral_div,integral_div,
    densityKernel_moment_H ha,densityKernel_moment_H hc]

theorem terminalDensity_moment_H (u v : ℕ) {s : ℕ} (hs : 1 < s) :
    (∫ x, |x| * terminalDensity u v s x) =
      2*(v:ℝ)/((s:ℝ)*u) * kernelMomentH (1/s) := by
  have ha : |1/(s:ℝ)| < 1 := by
    rw [abs_of_pos (by positivity),div_lt_one (by positivity)]
    exact_mod_cast hs
  simp_rw [terminalDensity,mul_left_comm |(_ : ℝ)| (2*(v:ℝ)/((s:ℝ)*u))]
  rw [integral_const_mul,densityKernel_moment_H ha]

end XXZ.Step70.Angles
