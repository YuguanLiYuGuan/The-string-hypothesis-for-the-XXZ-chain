import XXZ.PhaseFourLineCut

/-! A pointwise form of the limit shift relations away from x=0.
Angular comparison is tested against arbitrary continuous radial
functions before passing to point evaluation. -/
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology BoundedContinuousFunction NNReal
namespace XXZ.Step70.Angular
open Angles Harmonic
attribute [local instance] Harmonic.period
set_option maxHeartbeats 450000

variable {μ : Measure Cylinder} {c : ℝ≥0}

theorem shadow.cont (hm : shadow μ c) [IsFiniteMeasure μ] :
    Continuous (fun z : Cylinder => U μ z.1 z.2) := by
  let T (n : ℕ) (z : Cylinder) := ∫ w, clipped n (z.1-w.1) (z.2-w.2) ∂μ
  let F (z : Cylinder) := ∫ w, remainder (z.1-w.1) (z.2-w.2) ∂μ
  have ht (n) : Continuous (T n) := by
    refine continuous_of_dominated (μ:=μ) (F:=fun z w : Cylinder =>
      clipped n (z.1-w.1) (z.2-w.2)) (bound:=fun _ => -log (1-exp (-1/(n+1))))
      (fun z => (cut_comp n z).aestronglyMeasurable)
      (fun _ => Eventually.of_forall fun _ => cut_bound _ _ _) (integrable_const _) ?_
    refine Eventually.of_forall fun w => ?_
    simpa only [Function.comp_def, Pi.sub_apply, id_eq, Prod.fst_sub, Prod.snd_sub] using
      (clipped_cont n).comp (continuous_id.sub (continuous_const (y:=w)))
  have ht' : TendstoUniformly T F atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hlim := cost_limit.const_mul (c:ℝ)
    rw [mul_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
    intro p
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hm.cost n p.1 p.2) hn
  exact (ht'.continuous (Eventually.of_forall ht).frequently).neg.div_const 2

theorem shadow.cont_fix (hm : shadow μ c) [IsFiniteMeasure μ] (θ : CircleAngle) :
    Continuous (fun x => U μ x θ) := by
  simpa only [Function.comp_def] using hm.cont.comp
    (show Continuous (fun x : ℝ => (x,θ)) by fun_prop)

variable (f : ℝ →ᵇ ℝ) (θ : CircleAngle) (ν : FiniteMeasure Cylinder)

lemma integrable_on_cylinder :
    Integrable (Function.uncurry (fun x : ℝ => fun w : Cylinder =>
      remainder (x-w.1) (θ-w.2)*f x)) (volume.prod (ν:Measure Cylinder)) := by
  have hm : Measurable (Function.uncurry (fun x : ℝ => fun w : Cylinder =>
      remainder (x-w.1) (θ-w.2)*f x)) := by
    unfold remainder offset logRemainder cylinderLog Function.uncurry
    fun_prop
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  have h (w : Cylinder) : Integrable (fun x => remainder (x-w.1) (θ-w.2)*f x) :=
    by simpa only [contribution,sub_eq_add_neg] using (across f (-w.2) w.1).slices θ
  refine ⟨Eventually.of_forall h, (integrable_const (∫ x, logRemainder 0 x*‖f‖)).mono' ?_ ?_⟩
  · exact hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
  refine Eventually.of_forall (fun w => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  change (∫ x, ‖remainder (x-w.1) (θ-w.2)*f x‖) ≤ ∫ x, logRemainder 0 x*‖f‖
  have hh := (logRemainder_zero_integrable.comp_add_right (-w.1)).mul_const ‖f‖
  refine (integral_mono_ae (h w).norm hh ?_).trans_eq ?_
  · have hne : ∀ᵐ x : ℝ, x ≠ w.1 := by rw [ae_iff];simp
    filter_upwards [hne] with x hx
    rw [norm_mul,←sub_eq_add_neg x]
    exact mul_le_mul (logRemainder_bound _ (sub_ne_zero.mpr hx)) (f.norm_coe_le_norm x)
      (norm_nonneg _) ((norm_nonneg _).trans (logRemainder_bound 0 (sub_ne_zero.mpr hx)))
  exact integral_add_right_eq_self (fun x => logRemainder 0 x*‖f‖) (-w.1)

def radial (θ : CircleAngle) (x : ℝ) := ∫ w, remainder (x-w.1) (θ-w.2) ∂(ν:Measure Cylinder)

lemma radial_int : Integrable (fun x => radial ν θ x * f x) := by
  simpa only [Function.uncurry, integral_mul_const, radial] using
    (integrable_on_cylinder f θ ν).integral_prod_left

lemma radial_test : (∫ x, radial ν θ x * f x)=tested f ν θ := by
  simpa only [radial, integral_mul_const, x_integral, tested] using
    integral_integral_swap (integrable_on_cylinder f θ ν)

def flux (a : ℝ) (θ : CircleAngle) (x : ℝ) :=
  U (ν:Measure Cylinder) x (θ+half a) - U (ν:Measure Cylinder) x (θ-half a)

lemma flux_eq (a : ℝ) (x : ℝ) :
    flux ν a θ x*f x=(radial ν (θ-half a) x*f x-radial ν (θ+half a) x*f x)/2 := by
  unfold flux U radial
  ring

lemma flux_int (a : ℝ) : Integrable (fun x => flux ν a θ x*f x) := by
  simp only [flux_eq]
  exact ((radial_int _ _ _).sub (radial_int _ _ _)).div_const _

lemma flux_test (a : ℝ) : (∫ x, flux ν a θ x * f x) = signal f ν a θ := by
  simp only [flux_eq]
  rw [integral_div, integral_sub (radial_int _ _ _) (radial_int _ _ _),radial_test,radial_test]
  rfl

lemma test_le {g h : ℝ → ℝ} {x : ℝ} (hg : ContinuousAt g x) (hh : ContinuousAt h x)
    (he : ∀ f : ℝ →ᵇ ℝ, Integrable f → Integrable (fun y => g y*f y) ∧
      Integrable (fun y => h y*f y) ∧ (∫ y, g y*f y) = ∫ y, h y*f y) :
    g x ≤ h x := by
  by_contra! lt
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp (hh.eventually_lt hg lt)
  let f : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => max 0 (r-dist y x)) (by fun_prop) r (fun y => by
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le hr.le (sub_le_self _ dist_nonneg))
  have h₀ (y) : 0 ≤ f y := le_max_left _ _
  have h₁ (y) : 0 < f y ↔ dist y x < r :=
    show 0 < max 0 (r-dist y x) ↔ _ by simp
  have hf : Integrable f := by
    apply f.continuous.integrable_of_hasCompactSupport
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x r) ?_
    intro y hy
    exact ((h₁ y).mp ((h₀ y).lt_of_ne (Ne.symm (Function.mem_support.mp hy)))).le
  obtain ⟨hi,hj,hij⟩ := he f hf
  let u (y : ℝ) := g y*f y - h y*f y
  have hpos (y : ℝ) (hy : dist y x < r) : 0 < u y :=
    sub_pos.mpr (mul_lt_mul_of_pos_right (hb hy) ((h₁ y).mpr hy))
  have hn : ∀ᵐ y : ℝ, 0 ≤ u y := by
    filter_upwards with y
    by_cases h : dist y x < r
    · exact (hpos y h).le
    rw [show u y = 0 by simp [u,(h₀ y).antisymm' (le_of_not_gt (mt (h₁ y).mp h))]]
  have hnz : 0 < ∫ y, u y := by
    rw [integral_pos_iff_support_of_nonneg_ae hn (hi.sub hj)]
    exact lt_of_lt_of_le ((Metric.isOpen_ball (x:=x) (ε:=r)).measure_pos volume ⟨x,Metric.mem_ball_self hr⟩)
      (measure_mono fun y hy => (hpos y hy).ne')
  rw [show (∫ y, u y) = 0 by unfold u;rw [integral_sub hi hj,hij,sub_self]] at hnz
  exact lt_irrefl _ hnz

lemma radial_shift {a x : ℝ} {s : Samples} (hx : x ≠ 0) (hs : s.obeys a)
    (hu : Tendsto s.u atTop (𝓝 a)) (hr : Tendsto s.roots atTop (𝓝 ν))
    (hh : shadow (ν:Measure Cylinder) c)
    {i j : ℤ} (hd : segment a θ i j) :
    flux ν a θ x = piece a i j x θ := by
  have he (f : ℝ →ᵇ ℝ) (hf : Integrable f) :
      Integrable (fun y => flux ν a θ y*f y) ∧ Integrable (fun y => piece a i j y θ*f y) ∧
      (∫ y, flux ν a θ y*f y) = ∫ y, piece a i j y θ*f y :=
    ⟨flux_int _ _ _ _,(across_piece f a i j).slices θ,
      by rw [flux_test,piece_integral,evaluate hf hs hu hr hd]⟩
  have hg : ContinuousAt (flux ν a θ) x :=
    ((hh.cont_fix _).sub (hh.cont_fix _)).continuousAt
  have hc (b : CircleAngle) : ContinuousAt (fun t => remainder t b) x := by
    have hh := remainder_ct (p:=(x,b)) hx
    simpa only [Function.comp_def] using hh.comp (f:=fun t : ℝ => (t,b)) (x:=x)
      (show ContinuousAt (fun t => (t,b)) x by fun_prop)
  have hp : ContinuousAt (fun t => piece a i j t θ) x := by
    unfold piece combo; fun_prop
  exact le_antisymm (test_le hg hp he) (test_le hp hg (fun f hf =>
    ⟨(he f hf).2.1,(he f hf).1,(he f hf).2.2.symm⟩))

end XXZ.Step70.Angular
end
