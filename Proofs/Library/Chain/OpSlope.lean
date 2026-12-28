import Modulus
import Mathlib.Analysis.Complex.CauchyIntegral

/-! The estimate on output vectors is dominated by the bounded positive
operator at parameter R with no interaction and zero field. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Original
set_option maxHeartbeats 950000

def stepQuot (Δ w b a : ℂ) := slope (fun y => oneStep y Δ w) b a
def linkQuot (Δ w b a : ℂ) (s t : Triple) := slope (fun y => link y Δ w s t) b a

theorem stepQuot_ae (Δ w b a : ℂ) (f : H) :
    ∀ᵐ s ∂siteLaw, Integrable (fun q => linkQuot Δ w b a s (s.2.1,q) * f (s.2.1,q)) tailLaw ∧
      (stepQuot Δ w b a f) s = ∫ q, linkQuot Δ w b a s (s.2.1,q) * f (s.2.1,q) ∂tailLaw := by
  rw [stepQuot,slope_def_module,_root_.smul_apply,sub_apply]
  filter_upwards [Lp.coeFn_smul (a-b)⁻¹ (oneStep a Δ w f - oneStep b Δ w f),
    Lp.coeFn_sub (oneStep a Δ w f) (oneStep b Δ w f),
    oneStep_ae a Δ w f,oneStep_ae b Δ w f,
    row_integrable a Δ w (Lp.memLp f),row_integrable b Δ w (Lp.memLp f)]
    with s hc hs ha hb hi hj
  rw [hc,Pi.smul_apply,hs,Pi.sub_apply,ha,hb,row,row,← integral_sub hi hj,← integral_smul]
  simp only [linkQuot,slope_def_module,smul_eq_mul,mul_assoc,sub_mul]
  exact ⟨(hi.sub hj).const_mul _,True.intro⟩

theorem modulus_norm (f : H) : ‖modulus f‖ = ‖f‖ := by
  unfold modulus
  rw [Lp.norm_toLp,eLpNorm_norm,Lp.norm_def]
  exact Lp.aestronglyMeasurable f

theorem stepQuot_diff (Δ w b a d : ℂ) {c : ℝ} (R : ℝ) (hc : 0 ≤ c)
    (h : ∀ s t : Triple, ‖linkQuot Δ w b a s t - linkQuot Δ w b d s t‖ ≤
      c * ‖link R 0 0 s t‖) :
    ‖stepQuot Δ w b a - stepQuot Δ w b d‖ ≤ c * ‖realStep R 0 0‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  have hup : ‖c • realStep R 0 0 (modulus f)‖ ≤ c * ‖realStep R 0 0‖ * ‖f‖ := by
    rw [norm_smul,Real.norm_of_nonneg hc,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [modulus_norm])) hc
  refine le_trans (Lp.norm_le_norm_of_ae_le ?_) hup
  rw [sub_apply]
  filter_upwards [Lp.coeFn_sub (stepQuot Δ w b a f) (stepQuot Δ w b d f),
    stepQuot_ae Δ w b a f,stepQuot_ae Δ w b d f,
    Lp.coeFn_smul c (realStep R 0 0 (modulus f)),weighted_norm R 0 0 0 f,weighted_int R 0 0 0 f]
    with s hsub ha hd hsm hr hi
  rw [hsub,Pi.sub_apply,ha.2,hd.2,← integral_sub ha.1 hd.1,hsm,Pi.smul_apply,hr,
    smul_eq_mul,Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((le_abs_self _).trans' ?_)
  rw [← integral_const_mul]
  refine integral_mono (ha.1.sub hd.1).norm (hi.norm.const_mul c) fun q => ?_
  simp only [weighted,Complex.ofReal_zero,zero_mul,add_zero,← sub_mul,norm_mul]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _ _) (norm_nonneg _)

end XXZ.AnnalsGibbs.Original
