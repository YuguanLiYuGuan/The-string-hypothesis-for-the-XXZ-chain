import XXZ.PhaseFourLineLimits
import XXZ.PhaseFourGAngleInterval

/-! Step 70 §6. Continuous regularization in the radial variable. The
real marginal bound gives a uniform integral estimate in both variables. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology ENNReal NNReal
namespace XXZ.Step70.Angular
open Harmonic Angles
attribute [local instance] Harmonic.period
set_option maxHeartbeats 400000

def U (μ : Measure Cylinder) (x : ℝ) (θ : CircleAngle) :=
  -(∫ w, remainder (x-w.1) (θ-w.2) ∂μ)/2

def shadow (μ : Measure Cylinder) (c : ℝ≥0) := μ.map Prod.fst ≤ c • (volume : Measure ℝ)

theorem shadow_candidate {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hi : Irrational a) :
    ∃ c, shadow (candidate a) c := by
  let R := max (1-a) a
  have hR : R ∈ Ico (0:ℝ) 1 :=
    ⟨ha.1.le.trans (le_max_right _ _),max_lt (by linarith [ha.1]) ha.2⟩
  have hd := densityBound_pos hR
  let c : ℝ≥0 := ⟨2*densityBound R,by positivity⟩
  refine ⟨c,?_⟩
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.map_apply measurable_fst hS,_root_.smul_apply]
  change _ ≤ (c:ℝ≥0∞) * volume S
  rw [← ENNReal.ofReal_coe_nnreal]
  exact candidate_real_set_le ha hi hR (le_max_left _ _) (le_max_right _ _) S hS

def cut (n : ℕ) (t : ℝ) := max 0 (min 1 ((n+1)*|t|-1))
def clipped (n : ℕ) (t : ℝ) (θ : CircleAngle) := cut n t * remainder t θ

lemma cut_mem (n : ℕ) (t : ℝ) : cut n t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

lemma cut_small {n : ℕ} {t : ℝ} (ht : (n+1)*|t| ≤ 1) : cut n t=0 :=
  max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr ht))

lemma remainder_ct {p : Cylinder} (hp : p.1 ≠ 0) :
    ContinuousAt (fun z : Cylinder => remainder z.1 z.2) p := by
  have hn : 2*cosh p.1-2*cos (π-π*offset p.2) ≠ 0 := by
    linarith [one_lt_cosh.mpr hp,cos_le_one (π-π*offset p.2)]
  have h := offset_cont
  unfold remainder logRemainder cylinderLog
  fun_prop (disch:=exact hn)

lemma clipped_cont (n : ℕ) : Continuous (fun p : Cylinder => clipped n p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases h : p.1=0
  · have ht : Continuous (fun z : Cylinder => (n+1:ℝ)*|z.1|) := by fun_prop
    apply (continuousAt_const (y:=(0:ℝ))).congr
    filter_upwards [ht.continuousAt.eventually (gt_mem_nhds
      (show (n+1:ℝ)*|p.1| < 1 by simp [h]))] with y hy
    rw [clipped,cut_small (show (n+1:ℝ)*|y.1| ≤ 1 from le_of_lt hy),zero_mul]
  exact ContinuousAt.mul (f:=fun z : Cylinder => cut n z.1) (by unfold cut;fun_prop)
    (remainder_ct h)

lemma scale_pos {x : ℝ} (hx : 0 < x) : 0 < 1-exp (-x) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))

lemma zero_form {x : ℝ} (hx : x ≠ 0) : logRemainder 0 x = -log (1-exp (-|x|)) := by
  have he := wave_remainder 0 hx
  have h : offset 0=1 := by
    have := offset_eq (t:=1) (by simp)
    rwa [turn_end,abs_one] at this
  rw [remainder,h,mul_one,sub_self,←AddCircle.coe_zero (p:=2*π),Fusion.wave_coe,
    Complex.ofReal_zero,zero_mul,add_zero,←Complex.ofReal_exp,
    ←Complex.ofReal_one, ←Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg
      (scale_pos (abs_pos.mpr hx)).le] at he
  exact he

lemma cut_bound (n : ℕ) (x : ℝ) (θ : CircleAngle) :
    ‖clipped n x θ‖ ≤ -log (1-exp (-1/(n+1))) := by
  by_cases h : (n+1:ℝ)*|x| ≤ 1
  · rw [clipped,cut_small h,zero_mul,norm_zero]
    exact neg_nonneg.mpr (log_nonpos (by rw [neg_div];exact (scale_pos (by positivity)).le)
      (sub_le_self _ (exp_pos _).le))
  have hu : 1/(n+1:ℝ) < |x| := (div_lt_iff₀ (by positivity)).mpr (by rwa [mul_comm,← not_le])
  have hh := (show 0 < 1/(n+1:ℝ) by positivity).trans hu
  rw [clipped,norm_mul,Real.norm_of_nonneg (cut_mem _ _).1]
  refine (mul_le_of_le_one_left (norm_nonneg _) (cut_mem _ _).2).trans ?_
  refine (logRemainder_bound _ (abs_pos.mp hh)).trans ?_
  rw [zero_form (abs_pos.mp hh),neg_div]
  exact neg_le_neg (Real.log_le_log (scale_pos (by positivity))
    (sub_le_sub_left (exp_le_exp.mpr (neg_le_neg hu.le)) 1))

def cost (n : ℕ) (x : ℝ) := (1-cut n x)*logRemainder 0 x

lemma cost_int (n : ℕ) : Integrable (cost n) := by
  refine logRemainder_zero_integrable.mono
    (((continuous_const.sub (show Continuous (cut n) by unfold cut;fun_prop)).aestronglyMeasurable).mul
      logRemainder_zero_integrable.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [cost,norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr (cut_mem n x).2)]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (cut_mem _ _).1)

lemma cost_limit : Tendsto (fun n => ∫ x, cost n x) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => ∫ x, cost n x) atTop (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => (cost_int n).aestronglyMeasurable)
      logRemainder_zero_integrable.norm ?_ ?_
    · intro n; filter_upwards with x
      rw [cost,norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr (cut_mem n x).2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (cut_mem _ _).1)
    filter_upwards [cost_ae] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/|x|))] with n hn
    have he : 1 ≤ ((n:ℝ)+1)*|x|-1 := by
      linarith [(div_le_iff₀ (abs_pos.mpr hx)).mp hn,abs_nonneg x]
    rw [cost,cut,min_eq_left he,max_eq_right zero_le_one,sub_self,zero_mul]
  rwa [integral_zero] at ht

variable {μ : Measure Cylinder} {c : ℝ≥0}

lemma shadow.shift {b : ℝ → ℝ} (hm : shadow μ c) (hb : Integrable b) (x : ℝ) :
    Integrable (fun w : Cylinder => b (x-w.1)) μ := by
  have h : Integrable (fun y => b (x-y)) (c • volume) :=
    (hb.comp_sub_left x).smul_measure (show (c:ℝ≥0∞) ≠ ⊤ from ENNReal.coe_ne_top)
  exact (h.mono_measure hm).comp_measurable measurable_fst

lemma shadow.not_eq (hm : shadow μ c) (x : ℝ) : ∀ᵐ w ∂μ, x ≠ w.1 := by
  rw [ae_iff]
  have h : μ.map Prod.fst {x} ≤ (c • (volume : Measure ℝ)) {x} := hm _
  rw [Measure.map_apply measurable_fst (measurableSet_singleton _),_root_.smul_apply,
    Real.volume_singleton,smul_zero] at h
  exact measure_mono_null (by intro y hy;exact (not_not.mp hy).symm) (nonpos_iff_eq_zero.mp h)

lemma shadow.bound {b : ℝ → ℝ} (hm : shadow μ c) (hb : Integrable b)
    (hp : ∀ᵐ x : ℝ, 0 ≤ b x) (x : ℝ) :
    (∫ w, b (x-w.1) ∂μ) ≤ c * ∫ y, b y := by
  have h : Integrable (fun y => b (x-y)) (c • volume) :=
    (hb.comp_sub_left x).smul_measure (show (c:ℝ≥0∞) ≠ ⊤ from ENNReal.coe_ne_top)
  have he : ∀ᵐ y ∂(c • (volume : Measure ℝ)), 0 ≤ b (x-y) :=
    Measure.ae_smul_measure ((Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hp) _
  have hi := integral_mono_measure hm he h
  rw [integral_map measurable_fst.aemeasurable (h.mono_measure hm).aestronglyMeasurable,
    integral_smul_nnreal_measure,integral_sub_left_eq_self,NNReal.smul_def,smul_eq_mul] at hi
  exact hi

lemma shadow.int (hm : shadow μ c) (x : ℝ) (θ : CircleAngle) :
    Integrable (fun w => remainder (x-w.1) (θ-w.2)) μ := by
  refine (hm.shift logRemainder_zero_integrable x).mono' ?_ ?_
  · unfold remainder logRemainder cylinderLog offset
    exact Measurable.aestronglyMeasurable (by fun_prop)
  filter_upwards [hm.not_eq x] with w hw
  exact logRemainder_bound _ (sub_ne_zero.mpr hw)

lemma cut_comp (n : ℕ) (p : Cylinder) [IsFiniteMeasure μ] :
    Integrable (fun w : Cylinder => clipped n (p.1-w.1) (p.2-w.2)) μ := by
  refine (integrable_const _).mono' ?_ (Eventually.of_forall (fun w => cut_bound n (p.1-w.1) (p.2-w.2)))
  exact ((clipped_cont n).comp (continuous_const.sub continuous_id)).aestronglyMeasurable

lemma shadow.cost (hm : shadow μ c) (n : ℕ) (x : ℝ) (θ : CircleAngle) [IsFiniteMeasure μ] :
    ‖(∫ w, remainder (x-w.1) (θ-w.2) ∂μ) -
     (∫ w, clipped n (x-w.1) (θ-w.2) ∂μ)‖ ≤ (c:ℝ) * ∫ y, Angular.cost n y := by
  rw [←integral_sub (hm.int x θ) (cut_comp n (x,θ))]
  have hnon (y : ℝ) (hy : y ≠ 0) : 0 ≤ Angular.cost n y :=
    mul_nonneg (sub_nonneg.mpr (cut_mem _ _).2) ((norm_nonneg _).trans (logRemainder_bound 0 hy))
  refine (norm_integral_le_of_norm_le (hm.shift (cost_int n) x) ?_).trans
    (hm.bound (cost_int n) (cost_ae.mono hnon) x)
  filter_upwards [hm.not_eq x] with w hw
  simp only [clipped,Angular.cost,←one_sub_mul, norm_mul, Real.norm_of_nonneg
    (sub_nonneg.mpr (cut_mem _ _).2)]
  exact mul_le_mul_of_nonneg_left (logRemainder_bound _ (sub_ne_zero.mpr hw))
    (sub_nonneg.mpr (cut_mem _ _).2)

end XXZ.Step70.Angular
end
