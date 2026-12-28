import XXZ.PhaseFourLineSlope
import XXZ.PhaseFourFusionReal
import XXZ.PhaseFourFourierSamples
import XXZ.PhaseFourFourierLines

/-! Passing the radial kernel to AddCircle. Angles in slope estimates
are in units of π, so both one-sided constants are π². -/
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Angular
open Angles Harmonic
attribute [local instance] Harmonic.period
set_option maxHeartbeats 400000

def turnOf (t : ℝ) := ((π + π*t : ℝ) : CircleAngle)
def offset (θ : CircleAngle) := ‖θ - (π:CircleAngle)‖ / π

lemma turn_half (A t : ℝ) :
    turnOf (A+t) = turnOf A + half t := by
  simp only [turnOf,half,mul_add,←add_assoc,AddCircle.coe_add]

lemma offset_bound (θ : CircleAngle) : |offset θ| ≤ 1 := by
  unfold offset
  rw [abs_of_nonneg (by positivity), div_le_iff₀ pi_pos,one_mul]
  have hi := AddCircle.norm_le_half_period (x:=θ-(π:CircleAngle)) (2*π) two_pi_pos.ne'
  rw [abs_of_pos two_pi_pos] at hi
  linarith

lemma offset_lip (θ : CircleAngle) {t : ℝ} (ht : |t| ≤ 1) :
    ‖offset (θ+half t)-offset θ‖ ≤ ‖t‖ := by
  rw [offset,offset,←sub_div,norm_div,Real.norm_eq_abs π,abs_of_pos pi_pos,div_le_iff₀ pi_pos]
  rw [Real.norm_eq_abs]
  apply (abs_norm_sub_norm_le _ _).trans
  rw [show θ+half t-↑π-(θ-↑π)=half t by abel,half,
    (AddCircle.norm_coe_eq_abs_iff (2*π) two_pi_pos.ne').mpr (by
      rw [abs_mul,abs_of_pos pi_pos,abs_of_pos two_pi_pos]
      nlinarith [pi_pos]),abs_mul,abs_of_pos pi_pos,Real.norm_eq_abs,mul_comm]

lemma offset_eq {t : ℝ} (ht : |t| ≤ 1) : offset (turnOf t)=|t| := by
  rw [turnOf,offset,AddCircle.coe_add,add_sub_cancel_left,
    (AddCircle.norm_coe_eq_abs_iff (2*π) two_pi_pos.ne').mpr (by
      rw [abs_mul,abs_of_pos pi_pos,abs_of_pos two_pi_pos]
      nlinarith [pi_pos]),abs_mul,abs_of_pos pi_pos,mul_div_cancel_left₀ _ pi_ne_zero]

lemma turn_repr (θ : CircleAngle) : ∃ t : ℝ, |t| ≤ 1 ∧ θ = turnOf t := by
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective (θ-(π:CircleAngle))
  change (x:CircleAngle)=_ at hx
  let m : ℤ := round ((2*π)⁻¹*x)
  let t := (x-m*(2*π))/π
  refine ⟨t,?_,?_⟩
  · have h := offset_bound θ
    rw [offset,←hx,AddCircle.norm_eq] at h
    unfold t m
    rw [abs_div,abs_of_pos pi_pos]
    exact (abs_le.mp h).2
  rw [turnOf,AddCircle.coe_add,←sub_eq_iff_eq_add']
  unfold t
  rw [mul_div_cancel₀ _ pi_ne_zero,←zsmul_eq_mul,AddCircle.coe_sub,AddCircle.coe_zsmul,
    AddCircle.coe_period,smul_zero,sub_zero,hx]


end XXZ.Step70.Angular
end

/-! Symmetric second differences detect the atom at a selected angle.
All quotients here are with respect to the angle divided by π. -/
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Angular
open Angles Harmonic
attribute [local instance] Harmonic.period
set_option maxHeartbeats 400000

def F (f : ℝ →ᵇ ℝ) (y : ℝ) (θ : CircleAngle) := potential f y (offset θ)
def diff (g : CircleAngle → ℝ) (θ : CircleAngle) (h : ℝ) :=
  (g (θ+half h)+g (θ-half h)-2*g θ)/h

lemma half_neg (x : ℝ) : half (-x)= - half x := by
  rw [half,mul_neg,AddCircle.coe_neg,half]

variable (f : ℝ →ᵇ ℝ) (y : ℝ)
lemma F_repr {t : ℝ} (ht : |t| ≤ 1) : F f y (turnOf t)=potential f y t := by
  rw [F,offset_eq ht]
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,potential_even]

lemma F_lip (θ : CircleAngle) {h : ℝ} (hh : |h| ≤ 1) :
    ‖F f y (θ+half h)-F f y θ‖ ≤ π^2*‖f‖*‖h‖ := by
  refine (lip _ _ (offset_bound _) (offset_bound _)).trans ?_
  exact mul_le_mul_of_nonneg_left (offset_lip θ hh) (by positivity)

lemma diff_bound (θ : CircleAngle) {h : ℝ} (hh : |h| ≤ 1) :
    ‖diff (F f y) θ h‖ ≤ 2*(π^2*‖f‖) := by
  have hb := F_lip f y θ (show |-h| ≤ 1 by rwa [abs_neg])
  rw [half_neg,←sub_eq_add_neg,norm_neg] at hb
  unfold diff
  rw [show ∀ a b c : ℝ, a+b-2*c=(a-c)+(b-c) by intros;ring, norm_div]
  refine (div_le_div_of_nonneg_right ((norm_add_le _ _).trans
    (add_le_add (F_lip _ _ θ hh) hb)) (norm_nonneg _)).trans ?_
  rw [←two_mul,←mul_assoc]
  by_cases he : h = 0
  · simp [he]; positivity
  rw [mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr he)]

lemma turn_end : turnOf 1=0 := by
  rw [turnOf,show π+π*1=2*π by ring,AddCircle.coe_period]
lemma turn_neg_end : turnOf (-1)=0 := by
  rw [turnOf,show π+π*(-1)=0 by ring,AddCircle.coe_zero]

lemma diff_zero : Tendsto (diff (F f y) 0) (𝓝[>] (0:ℝ)) (𝓝 (-2*π^2*f y)) := by
  rw [show -2*π^2*f y = 2*(-(π^2*f y)) by ring]
  refine ((edge f y).const_mul 2).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
  have ht : |1-h| ≤ 1 := abs_le.mpr ⟨by linarith [hh.2],by linarith [hh.1]⟩
  have he : (0:CircleAngle)+half h=turnOf (-(1-h)) := by
    rw [show -(1-h)= -1+h by ring,turn_half,turn_neg_end]
  have hd : (0:CircleAngle)-half h=turnOf (1-h) := by
    rw [sub_eq_add_neg (1:ℝ),turn_half,half_neg,turn_end,sub_eq_add_neg]
  rw [diff,he,hd, F_repr f y (by rwa [abs_neg] : |-(1-h)|≤1),potential_even,
    F_repr _ _ ht, ←turn_end,F_repr _ _ (by norm_num : |(1:ℝ)| ≤ 1)]
  ring

end XXZ.Step70.Angular
end

/-! Integrating the slope jump on a single angular line. -/
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Angular
open Angles Harmonic
attribute [local instance] Harmonic.period
set_option maxHeartbeats 400000


lemma jump_of_onesided {f : ℝ → ℝ} {t A B : ℝ}
    (hm : HasDerivWithinAt f A (Iio t) t) (hp : HasDerivWithinAt f B (Ioi t) t) :
    Tendsto (fun h => (f (t+h)+f (t-h)-2*f t)/h) (𝓝[>] (0:ℝ)) (𝓝 (B-A)) := by
  have h : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have h₁ : Tendsto (fun x => t+x) (𝓝[>] (0:ℝ)) (𝓝[>] t) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using (tendsto_const_nhds (x:=t)).add h,
      (eventually_mem_nhdsWithin).mono fun x hy => show t<t+x from lt_add_of_pos_right t (show 0<x from hy)⟩
  have h₂ : Tendsto (fun x => t-x) (𝓝[>] (0:ℝ)) (𝓝[<] t) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using (tendsto_const_nhds (x:=t)).sub h,
      (eventually_mem_nhdsWithin).mono fun x hy => show t-x<t from sub_lt_self t (show 0<x from hy)⟩
  apply ((((hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hp).comp h₁).sub
    (((hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hm).comp h₂)).congr'
  filter_upwards with h
  simp only [Function.comp_apply,slope_def_field,add_sub_cancel_left,sub_sub_cancel_left,div_neg]
  ring

lemma diff_limit (f : ℝ →ᵇ ℝ) (y : ℝ) (θ : CircleAngle) :
    Tendsto (diff (F f y) θ) (𝓝[>] (0:ℝ))
      (𝓝 (if θ = 0 then -2*π^2*f y else 0)) := by
  split_ifs with h
  · subst θ; exact diff_zero f y
  obtain ⟨t,ht,rfl⟩ := turn_repr θ
  have hd : |t| < 1 := ht.lt_of_ne fun he => by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with hh|hh
    · exact h (by rw [hh,turn_end])
    · exact h (by rw [hh,turn_neg_end])
  have h₀ := potential_deriv f y hd
  have hv := jump_of_onesided (t:=t) h₀.hasDerivWithinAt h₀.hasDerivWithinAt
  rw [sub_self] at hv
  apply hv.congr'
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hd)] with x hx
  have hx₁ : |t+x| ≤ 1 := (abs_add_le _ _).trans (by
    rw [abs_of_pos hx.1];linarith [hx.2])
  have hx₂ : |t+ -x| ≤ 1 := (abs_add_le _ _).trans (by
    rw [abs_neg,abs_of_pos hx.1];linarith [hx.2])
  rw [diff,←turn_half, sub_eq_add_neg (turnOf t), ←half_neg,←turn_half,
    F_repr _ _ hx₁,F_repr _ _ hx₂,F_repr _ _ ht,sub_eq_add_neg t]

end XXZ.Step70.Angular
end

/-! Integrating the slope jump on a single angular line. -/
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Angular
open Angles Harmonic
attribute [local instance] Harmonic.period
set_option maxHeartbeats 400000


variable (f : ℝ →ᵇ ℝ) (μ : FiniteMeasure Cylinder) (θ : CircleAngle)
def fieldAt (θ : CircleAngle) (w : Cylinder) := F f w.1 (θ-w.2)
def tested (θ : CircleAngle) := ∫ w, fieldAt f θ w ∂(μ : Measure Cylinder)
def testMass (θ : CircleAngle) := ∫ y, f y ∂(projection μ θ:Measure ℝ)

lemma continuous_fieldAt : Continuous (fieldAt f θ) := by
  have hc : Continuous (fun w : Cylinder => (w.1,offset (θ-w.2))) := by unfold offset;fun_prop
  unfold fieldAt F
  simpa only [Function.comp_def] using (potential_cont f).comp hc

lemma fieldAt_integrable : Integrable (fieldAt f θ) (μ:Measure Cylinder) :=
  (integrable_const _).mono' (continuous_fieldAt f θ).aestronglyMeasurable
    (Eventually.of_forall fun w => potential_bound f w.1 (offset (θ-w.2)))

lemma diff_tested (h : ℝ) :
    diff (tested f μ) θ h =
      ∫ w, diff (F f w.1) (θ-w.2) h ∂(μ:Measure Cylinder) := by
  have ha : Integrable (fun w => fieldAt f (θ+half h) w + fieldAt f (θ-half h) w) (μ:Measure Cylinder) :=
    (fieldAt_integrable _ _ _).add (fieldAt_integrable _ _ _)
  unfold diff tested
  rw [← integral_add (fieldAt_integrable _ _ _) (fieldAt_integrable _ _ _),
    ←integral_const_mul, ←integral_sub ha
      ((fieldAt_integrable _ _ _).const_mul _),←integral_div]
  apply integral_congr_ae
  filter_upwards with w
  simp only [fieldAt,show θ+half h-w.2=θ-w.2+half h by abel,
    show θ-half h-w.2=θ-w.2-half h by abel]

theorem jump_tested :
    Tendsto (diff (tested f μ) θ) (𝓝[>] (0:ℝ)) (𝓝 (-2*π^2*testMass f μ θ)) := by
  let g (x : ℝ) (w : Cylinder) := diff (F f w.1) (θ-w.2) x
  have hs : MeasurableSet (line univ θ) := lineSubset_measurable MeasurableSet.univ θ
  have ht : Tendsto (fun x => ∫ w, g x w ∂(μ:Measure Cylinder)) (𝓝[>] (0:ℝ))
      (𝓝 (∫ w, (line univ θ).indicator (fun p => -2*π^2*f p.1) w ∂(μ:Measure Cylinder))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2*(π^2*‖f‖))
      (Eventually.of_forall fun x => ?_) ?_ (integrable_const _) (Eventually.of_forall fun w => ?_)
    · have h₁ (φ : CircleAngle) : Continuous (fun w : Cylinder => F f w.1 (θ-w.2+φ)) := by
        have hc : Continuous (fun w : Cylinder => (w.1,offset (θ-w.2+φ))) := by unfold offset;fun_prop
        simpa only [F,Function.comp_def] using (potential_cont f).comp hc
      simp only [g,diff,sub_eq_add_neg _ (half x)]
      exact (((h₁ _).add (h₁ _)).sub (continuous_const.mul
        (continuous_fieldAt f θ))).div_const x |>.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      exact Eventually.of_forall fun w => diff_bound _ _ _
        (by rw [abs_of_pos hx.1]; exact hx.2.le)
    · simpa only [g, Set.indicator,Set.mem_prod,Set.mem_univ,true_and,Set.mem_singleton_iff,
        line,sub_eq_zero,show (θ=w.2) ↔ (w.2=θ) from eq_comm] using diff_limit f w.1 (θ-w.2)
  rw [integral_indicator hs,integral_const_mul] at ht
  simp only [testMass,projection,FiniteMeasure.toMeasure_mk]
  rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
  exact ht.congr (fun h => (diff_tested _ _ _ h).symm)

end XXZ.Step70.Angular
end

/-! Integrating the slope jump on a single angular line. -/
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Angular
open Angles Harmonic
attribute [local instance] Harmonic.period
set_option maxHeartbeats 400000


variable (f : ℝ →ᵇ ℝ) (μ : FiniteMeasure Cylinder)

lemma offset_cont : Continuous offset := by unfold offset; fun_prop

lemma F_joint : Continuous (fun p : ℝ × CircleAngle => F f p.1 p.2) :=
  by
    have hc : Continuous (fun w : ℝ × CircleAngle => (w.1, offset w.2)) := continuous_fst.prodMk (offset_cont.comp continuous_snd)
    simpa only [F,Function.comp_def] using (potential_cont f).comp hc

lemma tested_cont : Continuous (tested f μ) := by
  refine continuous_of_dominated (F:=fieldAt f) (μ:=(μ:Measure Cylinder))
    (bound:=fun _ => ∫ x, logRemainder 0 x*‖f‖)
    (fun θ => (continuous_fieldAt f θ).aestronglyMeasurable)
    (fun _ => Eventually.of_forall fun _ => potential_bound _ _ _)
    (integrable_const _) ?_
  refine Eventually.of_forall fun w => ?_
  have hc : Continuous (fun θ : CircleAngle => (w.1, θ-w.2)) := by fun_prop
  simpa only [fieldAt,Function.comp_def] using (F_joint f).comp hc

lemma tested_bound (θ : CircleAngle) :
    ‖tested f μ θ‖ ≤ (μ:Measure Cylinder).real univ * (∫ x, logRemainder 0 x*‖f‖) := by
  simpa only [tested,integral_const,smul_eq_mul] using
    (norm_integral_le_of_norm_le (f:=fieldAt f θ)
      (integrable_const (μ:=(μ:Measure Cylinder)) (∫ x, logRemainder 0 x*‖f‖))
      (Eventually.of_forall fun w => potential_bound f w.1 (offset (θ-w.2))))

lemma tested_lip (θ : CircleAngle) {h : ℝ} (hh : |h| ≤ 1) :
    ‖tested f μ (θ+half h)-tested f μ θ‖ ≤
      (μ:Measure Cylinder).real univ * (π^2*‖f‖*‖h‖) := by
  unfold tested
  rw [← integral_sub (fieldAt_integrable _ _ _) (fieldAt_integrable _ _ _)]
  have he := norm_integral_le_of_norm_le
    (f:=fun w => fieldAt f (θ+half h) w-fieldAt f θ w)
    (integrable_const (μ:=(μ:Measure Cylinder)) (π^2*‖f‖*‖h‖))
    (Eventually.of_forall fun w => by
      simp only [fieldAt,show θ+half h-w.2=θ-w.2+half h by abel]
      exact F_lip _ _ _ hh)
  simpa only [integral_const,smul_eq_mul] using he

lemma tested_limit {ρ : ℕ → FiniteMeasure Cylinder} {ν : FiniteMeasure Cylinder}
    (hr : Tendsto ρ atTop (𝓝 ν)) (θ : CircleAngle) :
    Tendsto (fun i => tested f (ρ i) θ) atTop (𝓝 (tested f ν θ)) :=
  (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp hr
    (BoundedContinuousFunction.ofNormedAddCommGroup (fieldAt f θ) (continuous_fieldAt _ _)
      (∫ x, logRemainder 0 x*‖f‖) (fun _ => potential_bound _ _ _))

lemma limit_moving {ρ : ℕ → FiniteMeasure Cylinder} {ν : FiniteMeasure Cylinder}
    (hr : Tendsto ρ atTop (𝓝 ν)) (θ : CircleAngle) {u : ℕ → ℝ} {a : ℝ}
    (hu : Tendsto u atTop (𝓝 a)) :
    Tendsto (fun i => tested f (ρ i) (θ+half (u i))) atTop (𝓝 (tested f ν (θ+half a))) := by
  have hM : Tendsto (fun i => (ρ i : Measure Cylinder).real univ) atTop
      (𝓝 ((ν : Measure Cylinder).real univ)) := by
    simpa only [FunLike.coe_one,Pi.one_apply,integral_const,smul_eq_mul,mul_one] using
      (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp hr
        (1 : Cylinder →ᵇ ℝ)
  have hz : Tendsto (fun i => u i-a) atTop (𝓝 0) := by simpa using hu.sub_const a
  suffices hn : Tendsto (fun i => tested f (ρ i) (θ+half (u i))-tested f (ρ i) (θ+half a))
      atTop (𝓝 0) by simpa only [sub_add_cancel,zero_add] using hn.add (tested_limit f hr (θ+half a))
  apply squeeze_zero_norm' (a:=fun i => (ρ i:Measure Cylinder).real univ*(π^2*‖f‖*‖u i-a‖))
  · filter_upwards [hz.norm.eventually (gt_mem_nhds (by simp : ‖(0:ℝ)‖ < 1))] with i hi
    have he := tested_lip f (ρ i) (θ+half a) (h:=u i-a) (by rw [Real.norm_eq_abs] at hi;exact hi.le)
    rw [show θ+half a+half (u i-a) = θ+half (u i) by
      simp only [half,mul_sub,AddCircle.coe_sub]; abel] at he
    exact he
  · simpa only [norm_zero,mul_zero] using hM.mul (hz.norm.const_mul (π^2*‖f‖))

def signal (a : ℝ) (θ : CircleAngle) :=
  (tested f μ (θ-half a)-tested f μ (θ+half a))/2

theorem signal_limit {ρ : ℕ → FiniteMeasure Cylinder} {ν : FiniteMeasure Cylinder}
    (hr : Tendsto ρ atTop (𝓝 ν)) (θ : CircleAngle) {u : ℕ → ℝ} {a : ℝ}
    (hu : Tendsto u atTop (𝓝 a)) :
    Tendsto (fun i => signal f (ρ i) (u i) θ) atTop (𝓝 (signal f ν a θ)) := by
  simpa only [signal,half_neg,sub_eq_add_neg] using
    ((limit_moving f hr θ hu.neg).sub (limit_moving f hr θ hu)).div_const 2

theorem signal_jump (a : ℝ) (θ : CircleAngle) :
    Tendsto (diff (signal f μ a) θ) (𝓝[>] (0:ℝ))
      (𝓝 (π^2*(testMass f μ (θ+half a)-testMass f μ (θ-half a)))) := by
  have h := ((jump_tested f μ (θ-half a)).sub (jump_tested f μ (θ+half a))).div_const 2
  rw [show ∀ x y : ℝ, (-2*π^2*x- -2*π^2*y)/2=π^2*(y-x) by intros;ring] at h
  apply h.congr'
  filter_upwards with x
  simp only [diff,signal,show θ+half x-half a=θ-half a+half x by abel,
    show θ-half x-half a=θ-half a-half x by abel,
    show θ+half x+half a=θ+half a+half x by abel,
    show θ-half x+half a=θ+half a-half x by abel]
  ring

end XXZ.Step70.Angular
end
