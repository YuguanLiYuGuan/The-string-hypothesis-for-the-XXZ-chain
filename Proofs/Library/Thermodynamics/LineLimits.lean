import XXZ.PhaseFourLineDifferences
import XXZ.PhaseFourGAngleFirstEdges

/-! Integrating the slope jump on a single angular line. -/
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Angular
open Angles Harmonic
attribute [local instance] Harmonic.period
set_option maxHeartbeats 400000


open Fusion

-- This identity is local to PhaseFourGAnglePotentialSeries. The short
-- norm computation is repeated here to keep the earlier file unchanged.
private theorem logFormula (θ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    logRemainder θ x = -log ‖1-(exp (-|x|):ℂ)*Complex.exp (θ*Complex.I)‖ := by
  let r := exp (-|x|)
  let z := (r:ℂ)*Complex.exp (θ*Complex.I)
  have hr : r ∈ Ioo (0:ℝ) 1 :=
    ⟨exp_pos _,exp_lt_one_iff.mpr (neg_neg_of_pos (abs_pos.mpr hx))⟩
  have he : ‖1-z‖^2 = r*(2*cosh x - 2*cos θ) := by
    have hu : r*(2*cosh x - 2*cos θ) = 1-2*r*cos θ+r^2 := by
      rw [← cosh_abs x,cosh_eq,show r = exp (-|x|) from rfl,exp_neg]
      field_simp
      ring
    rw [hu,Complex.sq_norm,Complex.normSq_apply]
    unfold z
    rw [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
      Complex.re_ofReal_mul,Complex.im_ofReal_mul,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    linear_combination r^2 * sin_sq_add_cos_sq θ
  have hne : 2*cosh x - 2*cos θ ≠ 0 := by
    rw [cylinderSinh_norm]
    exact (mul_pos (by norm_num) (pow_pos (cylinderSinh_pos hx θ) 2)).ne'
  have hlog : logRemainder θ x = -log ‖1-z‖ := by
    have hl := congrArg Real.log he
    rw [log_pow,Nat.cast_ofNat,log_mul hr.1.ne' hne,show r = exp (-|x|) from rfl,log_exp] at hl
    rw [logRemainder,cylinderLog]
    linarith
  exact hlog


def remainder (x : ℝ) (θ : CircleAngle) := logRemainder (π-π*offset θ) x

lemma wave_remainder (θ : CircleAngle) {x : ℝ} (hx : x ≠ 0) :
    remainder x θ = -log ‖1-wave (-|x|) θ‖ := by
  obtain ⟨t,ht,rfl⟩ := turn_repr θ
  have he : logRemainder (π-π*|t|) x=logRemainder (π+π*t) x := by
    simp only [logRemainder,cylinderLog,show cos (π+π*t) = -cos (π*t) by rw [add_comm,cos_add_pi],cos_pi_sub,
      show π*|t|=|π*t| by rw [abs_mul, abs_of_pos pi_pos],cos_abs]
  rw [remainder,offset_eq ht,he,logFormula _ hx,turnOf,wave_coe,
    Complex.exp_add,Complex.ofReal_exp]

lemma remainder_field (x a : ℝ) (θ : CircleAngle) (j : ℤ) (hx : x ≠ 0) :
    remainder x (θ+j • turn a) =
      (|x| - log 4 - field x a θ j)/2 := by
  have hp : 0 < (cosh x+cos (score a θ j))/2 := by
    linarith [one_lt_cosh.mpr hx,neg_one_le_cos (score a θ j)]
  have he : π*offset (θ+j • turn a)=score a θ j := by
    rw [offset,mul_div_cancel₀ _ pi_ne_zero,score,show θ+j • turn a-↑π=θ-↑π+j • turn a by abel]
  rw [remainder,he,logRemainder,cylinderLog,cos_pi_sub,field,
    show 2*cosh x-2* -cos (score a θ j)=4*((cosh x+cos (score a θ j))/2) by ring,
    Real.log_mul (by norm_num) hp.ne']
  ring

lemma packet_real {x : ℝ} {w : Cylinder} (hx : x ≠ w.1) (θ b : CircleAngle) :
    packet x b w θ =
      ((remainder (x-w.1) (θ-b-w.2)-remainder (x-w.1) (θ+b-w.2):ℝ):ℂ) := by
  rw [wave_remainder _ (sub_ne_zero.mpr hx),wave_remainder _ (sub_ne_zero.mpr hx)]
  simp only [packet,Pi.sub_apply,Harmonic.kernel,slope_eq,
    sub_eq_add_neg,Complex.ofReal_add,Complex.ofReal_neg]
  ring

lemma x_integral (f : ℝ →ᵇ ℝ) (θ : CircleAngle) (w : Cylinder) :
    (∫ x, remainder (x-w.1) (θ-w.2)*f x) = fieldAt f θ w := by
  rw [←integral_add_right_eq_self
    (fun x => remainder (x-w.1) (θ-w.2)*f x) w.1]
  simp only [add_sub_cancel_right]
  rfl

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


open Fusion

/-- Functions of the radial variable and the angle that can be integrated
in either order, including after restricting the angular variable. -/
structure Across (r : ℝ → CircleAngle → ℝ) : Prop where
  slices : ∀ θ, Integrable (fun x => r x θ)
  both : ∀ (σ : Measure CircleAngle) [IsFiniteMeasure σ],
    Integrable (Function.uncurry r) (volume.prod σ)

namespace Across
variable {r s : ℝ → CircleAngle → ℝ}
lemma add (hr : Across r) (hs : Across s) : Across (fun x θ => r x θ + s x θ) :=
  ⟨fun θ => (hr.slices θ).add (hs.slices θ),fun σ _ => (hr.both σ).add (hs.both σ)⟩

lemma sub (hr : Across r) (hs : Across s) : Across (fun x θ => r x θ - s x θ) :=
  ⟨fun θ => (hr.slices θ).sub (hs.slices θ),fun σ _ => (hr.both σ).sub (hs.both σ)⟩

lemma scale (hr : Across r) (a : ℝ) : Across (fun x θ => r x θ * a) :=
  ⟨fun θ => (hr.slices θ).mul_const a,fun σ _ => (hr.both σ).mul_const a⟩

lemma zero : Across (fun _ _ => 0) :=
  ⟨fun _ => integrable_zero _ _ _,fun _ _ => integrable_zero _ _ _⟩

theorem swap (hr : Across r) (σ : Measure CircleAngle) [IsFiniteMeasure σ] :
    (∫ x, ∫ θ, r x θ ∂σ) = ∫ θ, (∫ x, r x θ) ∂σ :=
  integral_integral_swap (hr.both σ)
end Across

variable (f : ℝ →ᵇ ℝ)
def contribution (b : CircleAngle) (y : ℝ) (x : ℝ) (θ : CircleAngle) :=
  remainder (x-y) (θ+b)*f x

lemma across (b : CircleAngle) (y : ℝ) : Across (contribution f b y) := by
  let B (x : ℝ) := logRemainder 0 (x-y)*‖f‖
  have hm : Measurable (Function.uncurry (contribution f b y)) := by
    unfold contribution remainder offset logRemainder cylinderLog Function.uncurry
    fun_prop
  have hi : Integrable B := by
    simpa only [B, sub_eq_add_neg] using
      (logRemainder_zero_integrable.comp_add_right (-y)).mul_const ‖f‖
  have he : ∀ᵐ x : ℝ, ∀ θ, ‖contribution f b y x θ‖ ≤ B x := by
    filter_upwards [show ∀ᵐ x : ℝ, x ≠ y by rw [ae_iff];simp] with x hx θ
    unfold contribution remainder B
    rw [norm_mul]
    exact mul_le_mul (logRemainder_bound _ (sub_ne_zero.mpr hx)) (f.norm_coe_le_norm _)
      (norm_nonneg _) ((norm_nonneg _).trans (logRemainder_bound 0 (sub_ne_zero.mpr hx)))
  refine ⟨fun θ => hi.mono' ?_ (he.mono fun _ h => h θ),fun σ _ =>
    (hi.comp_fst σ).mono' hm.aestronglyMeasurable ?_⟩
  · exact (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · exact (Measure.quasiMeasurePreserving_fst.ae he).mono fun p h => h p.2

def term (b : CircleAngle) (w : Cylinder) (x : ℝ) (θ : CircleAngle) :=
  contribution f (-b-w.2) w.1 x θ - contribution f (b-w.2) w.1 x θ

lemma term_across (b : CircleAngle) (w : Cylinder) : Across (term f b w) :=
  (across f _ _).sub (across f _ _)

lemma term_integral (b : CircleAngle) (w : Cylinder) (θ : CircleAngle) :
    (∫ x, term f b w x θ) = fieldAt f (θ-b) w - fieldAt f (θ+b) w := by
  unfold term
  rw [integral_sub ((across _ _ _).slices _) ((across _ _ _).slices _)]
  simp only [contribution,show θ+(-b-w.2)=θ-b-w.2 by abel,show θ+(b-w.2)=θ+b-w.2 by abel,
    x_integral]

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


open Fusion
variable (f : ℝ →ᵇ ℝ)
def terms (b : CircleAngle) (s : Multiset Cylinder) (x : ℝ) (θ : CircleAngle) :=
  (s.map fun w => term f b w x θ).sum
lemma terms_cons (b : CircleAngle) (w : Cylinder) (s : Multiset Cylinder) :
    terms f b (w ::ₘ s)=fun x θ => term f b w x θ + terms f b s x θ := by
  funext x θ; simp only [terms,Multiset.map_cons,Multiset.sum_cons]

lemma terms_across (b : CircleAngle) (s : Multiset Cylinder) : Across (terms f b s) := by
  induction s using Multiset.induction_on with
  | empty => rw [show terms f b 0=fun _ _ => 0 by funext x θ; simp [terms]]; exact Across.zero
  | cons w s ih => rw [terms_cons];exact (term_across _ _ _).add ih

lemma integral_terms (b : CircleAngle) (s : Multiset Cylinder) (θ : CircleAngle) :
    (∫ x, terms f b s x θ) =
      (s.map (fieldAt f (θ-b))).sum - (s.map (fieldAt f (θ+b))).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [terms]
  | cons w s ih =>
    rw [terms_cons,integral_add ((term_across _ _ _).slices _) ((terms_across _ _ _).slices _),
      term_integral,ih, Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,Multiset.sum_cons]
    ring

lemma complex_terms (b : CircleAngle) (s : Multiset Cylinder) (θ : CircleAngle)
    {x : ℝ} (hx : ∀ w ∈ s, x ≠ w.1) :
    (terms f b s x θ : ℂ) = (s.map fun w => packet x b w θ).sum * (f x:ℂ) := by
  induction s using Multiset.induction_on with
  | empty => simp [terms]
  | cons w s ih =>
    rw [terms_cons,Complex.ofReal_add,ih (fun y hy => hx y (Multiset.mem_cons_of_mem hy)),
      Multiset.map_cons,Multiset.sum_cons,packet_real (hx w (Multiset.mem_cons_self _ _)) θ b]
    simp only [term,contribution,show θ+(-b-w.2)=θ-b-w.2 by abel,
      show θ+(b-w.2)=θ+b-w.2 by abel,Complex.ofReal_sub,Complex.ofReal_mul]
    ring

variable (s : Samples) (i : ℕ)

def finite (i : ℕ) (x : ℝ) (θ : CircleAngle) :=
  terms f (half (s.u i)) (lifts (s.P i)) x θ * (2*(s.n i:ℝ))⁻¹

lemma finite_across : Across (finite f s i) :=
  (terms_across _ _ _).scale _

lemma finite_integral (θ : CircleAngle) :
    (∫ x, finite f s i x θ) = signal f (s.roots i) (s.u i) θ := by
  unfold finite
  rw [integral_mul_const,integral_terms]
  simp only [signal,tested,Samples.roots,empirical_eval,smul_eq_mul,mul_inv_rev,div_eq_mul_inv]
  ring

lemma finite_eq {x : ℝ} (hx : ∀ i, Off x (s.P i)) (θ : CircleAngle) :
    finite f s i x θ = s.vals x θ i * f x := by
  apply Complex.ofReal_injective
  unfold finite
  rw [Complex.ofReal_mul,complex_terms _ _ _ _ (hx i),Complex.ofReal_mul,s.vals_eq hx]
  simp only [Samples.seriesSum,FourierSum,Complex.ofReal_inv,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Complex.ofReal_natCast,div_eq_mul_inv]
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


open AddCircle
abbrev haar : Measure CircleAngle := haarAddCircle

lemma integrable_of_cont {g : CircleAngle → ℝ} (hc : Continuous g) : Integrable g haar :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma integrals_of_square {g : ℕ → CircleAngle → ℝ} {z : CircleAngle → ℝ} {S : Set CircleAngle}
    {C : ℝ} (hg : ∀ n, Continuous (g n)) (hz : Continuous z)
    (hb : ∀ n, (∫ θ, (g n θ)^2 ∂haar) ≤ C)
    (ht : ∀ᵐ θ ∂haar.restrict S, Tendsto (fun n => g n θ) atTop (𝓝 (z θ))) :
    Tendsto (fun n => ∫ θ in S, g n θ ∂haar) atTop (𝓝 (∫ θ in S, z θ ∂haar)) := by
  obtain ⟨M,hM⟩ := (isCompact_range hz.norm).bddAbove
  have he (θ) : ‖z θ‖ ≤ M := hM (mem_range_self θ)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K,hK⟩ := exists_gt (max (max M 0) (C/(ε/2)))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hK
  obtain ⟨hm,hk⟩ := max_lt_iff.mp h₁
  have hc : C/K < ε/2 := (div_lt_iff₀ hk).mpr (by rw [mul_comm]; exact (div_lt_iff₀ (half_pos hε)).mp h₂)
  let w (n : ℕ) θ := min ‖g n θ-z θ‖ (2*K)
  have hw (n) : Continuous (w n) := ((hg n).sub hz).norm.min continuous_const
  have hl : Tendsto (fun n => ∫ θ in S, w n θ ∂haar) atTop
      (𝓝 (∫ _ in S, (0:ℝ) ∂haar)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 2*K)
      (fun n => (hw n).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · exact fun n => ae_of_all _ fun θ => by
        rw [Real.norm_of_nonneg (show 0 ≤ w n θ from le_min (norm_nonneg _) (by positivity))]
        exact min_le_right _ _
    filter_upwards [ht] with θ hθ
    simpa [w,min_eq_left (show 0 ≤ 2*K by positivity)] using
      (hθ.sub_const (z θ)).norm.min (tendsto_const_nhds (x:=2*K))
  rw [integral_zero] at hl
  filter_upwards [hl.eventually (gt_mem_nhds (half_pos hε))] with n hn
  have hs := integrable_of_cont ((hg n).pow 2)
  rw [dist_eq_norm,← integral_sub (integrable_of_cont (hg n)).integrableOn
    (integrable_of_cont hz).integrableOn]
  apply lt_of_le_of_lt (norm_integral_le_integral_norm _)
  apply lt_of_le_of_lt (integral_mono
    (integrable_of_cont ((hg n).sub hz).norm).integrableOn
    ((integrable_of_cont (hw n)).integrableOn.add (hs.integrableOn.div_const K)) ?_)
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_of_cont (hw n)).integrableOn (hs.integrableOn.div_const K),integral_div]
    have hv := (div_le_div_of_nonneg_right ((setIntegral_le_integral hs
      (Eventually.of_forall fun θ => sq_nonneg _) (s:=S)).trans (hb n)) hk.le).trans_lt hc
    change (∫ θ in S, w n θ ∂haar) < ε/2 at hn
    linarith
  intro θ
  change ‖g n θ-z θ‖ ≤ min ‖g n θ-z θ‖ (2*K)+(g n θ)^2/K
  rcases le_total ‖g n θ-z θ‖ (2*K) with hh|hh
  · rw [min_eq_left hh]; exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right hh]
    have hb₀ : K ≤ ‖g n θ‖ := by linarith [norm_sub_le (g n θ) (z θ),he θ]
    have hl₀ : ‖g n θ‖ ≤ (g n θ)^2/K := by
      rw [le_div_iff₀ hk,Real.norm_eq_abs]
      rw [Real.norm_eq_abs] at hb₀
      nlinarith [sq_abs (g n θ)]
    linarith [norm_sub_le (g n θ) (z θ),he θ]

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


open Fusion

def segment (a : ℝ) (θ : CircleAngle) (i j : ℤ) : Prop :=
  Allowed (score a θ) i 0 ∧ Allowed (score a θ) 0 j ∧ Allowed (score a θ) i j

def combo (i j : ℤ) (a b c : ℝ) :=
  -2*((bias i j - bias i 0)*a + (bias i 0-bias 0 j)*b + (bias 0 j-bias i j)*c)

def piece (a : ℝ) (i j : ℤ) (x : ℝ) (θ : CircleAngle) :=
  combo i j (remainder x (θ+i • turn a)) (remainder x θ) (remainder x (θ+j • turn a))

def pieceTest (f : ℝ →ᵇ ℝ) (a : ℝ) (i j : ℤ) (θ : CircleAngle) :=
  combo i j (F f 0 (θ+i • turn a)) (F f 0 θ) (F f 0 (θ+j • turn a))

lemma combo_eq (i j : ℤ) (a b c : ℝ) :
    combo i j a b c = a * (2*(bias i 0 - bias i j)) +
    b * (2*(bias 0 j - bias i 0)) + c * (2*(bias i j-bias 0 j)) := by
  rw [combo]; ring

lemma piece_cont (a : ℝ) (i j : ℤ) {x : ℝ} (hx : x ≠ 0) : Continuous (piece a i j x) := by
  have h : Continuous (remainder x) := by
    have hn (θ : CircleAngle) : 2*cosh x - 2*cos (π-π*offset θ) ≠ 0 := by
      linarith [one_lt_cosh.mpr hx,cos_le_one (π-π*offset θ)]
    unfold remainder logRemainder cylinderLog
    have hh := offset_cont
    fun_prop (disch := exact hn _)
  unfold piece combo;fun_prop

lemma pieceTest_cont (f : ℝ →ᵇ ℝ) (a : ℝ) (i j : ℤ) : Continuous (pieceTest f a i j) := by
  have h : Continuous (F f 0) := by
    simpa only [Function.comp_def] using (F_joint f).comp (show Continuous (fun θ : CircleAngle => ((0:ℝ),θ)) by fun_prop)
  unfold pieceTest combo;fun_prop

lemma across_piece (f : ℝ →ᵇ ℝ) (a : ℝ) (i j : ℤ) :
    Across (fun x θ => piece a i j x θ*f x) := by
  have hr := (((across f (i • turn a) 0).scale (2*(bias i 0-bias i j))).add
    ((across f 0 0).scale (2*(bias 0 j-bias i 0)))).add
    ((across f (j • turn a) 0).scale (2*(bias i j-bias 0 j)))
  simpa only [contribution,sub_zero,add_zero,mul_right_comm _ (f _),piece,combo_eq,add_mul] using hr

lemma piece_integral (f : ℝ →ᵇ ℝ) (a : ℝ) (i j : ℤ) (θ : CircleAngle) :
    (∫ x, piece a i j x θ*f x) = pieceTest f a i j θ := by
  have h (b : CircleAngle) : Integrable (fun x => remainder x b*f x) := by
    simpa only [contribution,sub_zero,add_zero] using (across f 0 0).slices b
  have he (b : CircleAngle) : (∫ x, remainder x b*f x) = F f 0 b := by
    simp only [F,potential,add_zero,remainder]
  simp only [piece,pieceTest,combo_eq,add_mul,mul_right_comm _ _ (f _)]
  have hsum (t : CircleAngle) (d e : ℝ) : Integrable (fun x => remainder x t * f x * d + remainder x θ * f x * e) := ((h t).mul_const d).add ((h θ).mul_const e)
  rw [integral_add (hsum _ _ _) ((h _).mul_const _),
    integral_add ((h _).mul_const _) ((h _).mul_const _)]
  simp only [integral_mul_const,he]

lemma vals_limit {a x : ℝ} {θ : CircleAngle} {i j : ℤ}
    {s : Samples} {φ : ℕ → ℕ} (hx : x ≠ 0) (hd : segment a θ i j)
    (he : s.eqns a x φ θ) :
    Tendsto (fun n => s.vals x θ (φ n)) atTop (𝓝 (piece a i j x θ)) := by
  obtain ⟨h0,h1,h2⟩ := hd
  have hv := ((he i j h2).sub (he i 0 h0)).sub (he 0 j h1)
  have heq : mainA (field x a θ) i j-field x a θ i -
      (mainA (field x a θ) i 0-field x a θ i) -
      (mainA (field x a θ) 0 j-field x a θ 0)=piece a i j x θ := by
    have hh := remainder_field x a θ 0 hx
    rw [zero_smul,add_zero] at hh
    rw [piece,combo,remainder_field _ _ _ _ hx,remainder_field _ _ _ _ hx,hh]
    unfold mainA;ring
  rw [heq] at hv
  exact hv.congr (fun n => by simp only [Samples.vals];ring)

end XXZ.Step70.Angular
end

/-! Integrating the slope jump on a single angular line. -/
noncomputable section
open MeasureTheory Real Filter Set
open scoped ENNReal Topology BoundedContinuousFunction
namespace XXZ.Step70.Angular
open Angles Harmonic
attribute [local instance] Harmonic.period
set_option maxHeartbeats 400000


variable (s : Samples) {x : ℝ}

lemma v_cont (hx : ∀ i, Off x (s.P i)) (n : ℕ) :
    Continuous (fun θ => s.vals x θ n) := by
  have h : Continuous (s.seriesSum x n) := (FourierSum_bdd (hx n) (s.bound n) _).1
  rw [show s.seriesSum x n = (fun θ => (s.vals x θ n:ℂ)) by
    funext θ;exact (s.vals_eq hx _ _).symm] at h
  simpa [Function.comp_def] using Complex.continuous_re.comp h

lemma v_sq (hx : ∀ i, Off x (s.P i)) (n : ℕ) :
    (∫ θ, (s.vals x θ n)^2 ∂haar) ≤ Harmonic.bound 2 := by
  have h : Bdd 2 (s.seriesSum x n) := FourierSum_bdd (hx n) (s.bound n) _
  rw [show s.seriesSum x n = (fun θ => (s.vals x θ n:ℂ)) by
    funext θ;exact (s.vals_eq hx _ _).symm] at h
  simpa only [haar,Complex.norm_real,Real.norm_eq_abs,sq_abs] using h.sq

lemma v_bound (hx : ∀ i, Off x (s.P i)) (n : ℕ) (S : Set CircleAngle) :
    ‖∫ θ in S, s.vals x θ n ∂haar‖ ≤ 1+Harmonic.bound 2 := by
  let v := fun θ => s.vals x θ n
  have hc : Continuous v := v_cont s hx n
  have hsq : Integrable (fun θ => v θ ^ 2) haar := integrable_of_cont (hc.pow 2)
  have hv : (∫ θ in S, ‖v θ‖ ∂haar) ≤ ∫ θ, ‖v θ‖ ∂haar :=
    setIntegral_le_integral (integrable_of_cont hc.norm) (Eventually.of_forall fun _ => norm_nonneg _)
  have hh : (∫ θ, ‖v θ‖ ∂haar) ≤ ∫ θ, 1+v θ^2 ∂haar := by
    apply integral_mono (integrable_of_cont hc.norm) ((integrable_const _).add hsq)
    intro θ
    change ‖v θ‖ ≤ 1+v θ ^2
    rw [Real.norm_eq_abs];nlinarith [sq_nonneg (|v θ|-1),sq_abs (v θ)]
  rw [integral_add (integrable_const _) hsq,integral_const,probReal_univ,one_smul] at hh
  exact (norm_integral_le_integral_norm _).trans (hv.trans (hh.trans
    (add_le_add_right (v_sq _ hx n) 1)))

variable {a : ℝ} {i j : ℤ} {S : Set CircleAngle}

lemma angular_integral (hs : s.obeys a) (hS : MeasurableSet S)
    (hd : ∀ θ ∈ S, segment a θ i j) :
    ∀ᵐ x : ℝ, Tendsto (fun n => ∫ θ in S, s.vals x θ n ∂haar) atTop
      (𝓝 (∫ θ in S, piece a i j x θ ∂haar)) := by
  filter_upwards [hs,s.off,cost_ae] with x he hx hx0
  rw [tendsto_def]
  intro T hT
  change ∀ᶠ n in atTop, (∫ θ in S, s.vals x θ n ∂haar) ∈ T
  by_contra hn
  obtain ⟨ψ,hψ,hbad⟩ := extraction_of_frequently_atTop
    (show ∃ᶠ n in atTop, (∫ θ in S, s.vals x θ n ∂haar) ∉ T by simpa [Filter.Frequently] using hn)
  obtain ⟨φ,hφ,hh⟩ := he ψ hψ.tendsto_atTop
  rw [AddCircle.volume_eq_smul_haarAddCircle,Measure.ae_ennreal_smul_measure_iff
    (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'] at hh
  have ht := integrals_of_square (S:=S)
    (g:=fun n θ => s.vals x θ (ψ (φ n))) (fun _ => v_cont _ hx _)
    (piece_cont a i j hx0) (fun _ => v_sq _ hx _) (by
      filter_upwards [ae_restrict_mem hS,ae_restrict_of_ae hh] with θ hθ h₁
      exact vals_limit hx0 (hd _ hθ) h₁)
  obtain ⟨n,hn⟩ := (ht.eventually hT).exists
  exact hbad (φ n) hn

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


variable (s : Samples) (f : ℝ →ᵇ ℝ) {μ : FiniteMeasure Cylinder}
  {a : ℝ} {i j : ℤ} {S : Set CircleAngle}

theorem integral_limit (hs : s.obeys a) (hf : Integrable f)
    (hS : MeasurableSet S) (hd : ∀ θ ∈ S, segment a θ i j) :
    Tendsto (fun n => ∫ θ in S, signal f (s.roots n) (s.u n) θ ∂haar) atTop
      (𝓝 (∫ θ in S, pieceTest f a i j θ ∂haar)) := by
  let ρ := haar.restrict S
  have ht : Tendsto (fun n => ∫ x, ∫ θ, finite f s n x θ ∂ρ) atTop
      (𝓝 (∫ x, ∫ θ, piece a i j x θ*f x ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => (1+Harmonic.bound 2)*‖f x‖)
      (fun n => ((finite_across f s n).both ρ).integral_prod_left.aestronglyMeasurable)
      (hf.norm.const_mul _) (fun n => ?_) ?_
    · filter_upwards [s.off] with x hx
      simp only [finite_eq f s n hx,integral_mul_const,norm_mul]
      exact mul_le_mul_of_nonneg_right (v_bound s hx n S) (norm_nonneg _)
    filter_upwards [angular_integral s hs hS hd,s.off] with x hx ho
    simpa only [finite_eq f s _ ho,integral_mul_const,ρ] using hx.mul_const (f x)
  rw [(across_piece f a i j).swap ρ] at ht
  simpa only [(finite_across f s _).swap ρ,finite_integral,piece_integral,ρ] using ht

lemma signal_cont (a : ℝ) : Continuous (signal f μ a) := by
  have := tested_cont f μ
  unfold signal; fun_prop

theorem limit_identity (hs : s.obeys a) (hf : Integrable f)
    (hu : Tendsto s.u atTop (𝓝 a)) (hr : Tendsto s.roots atTop (𝓝 μ))
    (hS : MeasurableSet S) (hd : ∀ θ ∈ S, segment a θ i j) :
    (∫ θ in S, signal f μ a θ ∂haar) = ∫ θ in S, pieceTest f a i j θ ∂haar := by
  have hM : Tendsto (fun i => (s.roots i : Measure Cylinder).real univ) atTop
      (𝓝 ((μ : Measure Cylinder).real univ)) := by
    simpa only [FunLike.coe_one,Pi.one_apply,integral_const,smul_eq_mul,mul_one] using
      (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp hr
        (1 : Cylinder →ᵇ ℝ)
  let B := ∫ x, logRemainder 0 x*‖f‖
  apply tendsto_nhds_unique _ (integral_limit s f hs hf hS hd)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => (μ:Measure Cylinder).real univ*B+1)
    (Eventually.of_forall fun n => (signal_cont f _).aestronglyMeasurable) ?_ (integrable_const _)
    (Eventually.of_forall fun θ => signal_limit f hr θ hu)
  filter_upwards [(hM.mul_const B).eventually (gt_mem_nhds (lt_add_one _))] with n hn
  filter_upwards with θ
  rw [signal,norm_div,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  apply (norm_sub_le _ _).trans
  exact (add_le_add (tested_bound _ _ _) (tested_bound _ _ _)).trans (show
    _ ≤ ((μ:Measure Cylinder).real univ*B+1)*2 by
      rw [mul_two];exact add_le_add hn.le hn.le)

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


open Fusion

lemma open_allowed (a : ℝ) (i j : ℤ) (hij : i < j) :
    IsOpen {θ | Allowed (score a θ) i j} := by
  have hc (k : ℤ) : Continuous (fun θ => score a θ k) := by unfold score;fun_prop
  have he : {θ | Allowed (score a θ) i j} =
      ⋂ k ∈ Ioo i j, {θ | score a θ i < score a θ k ∧ score a θ j < score a θ k} := by
    ext θ;simp [Allowed,hij,imp_and]
  rw [he]
  exact (finite_Ioo i j).isOpen_biInter fun k _ =>
    (isOpen_lt (hc i) (hc k)).inter (isOpen_lt (hc j) (hc k))

lemma point_order {g z : CircleAngle → ℝ} (hg : Continuous g) (hz : Continuous z)
    {S : Set CircleAngle} (hS : IsOpen S) {θ : CircleAngle} (hθ : θ ∈ S)
    (he : ∀ T ⊆ S, MeasurableSet T → (∫ ψ in T, g ψ ∂haar) = ∫ ψ in T, z ψ ∂haar) :
    g θ ≤ z θ := by
  by_contra! h
  obtain ⟨u,h₁,h₂⟩ := exists_between h
  obtain ⟨v,h₃,h₄⟩ := exists_between h₂
  let T := S ∩ {ψ | z ψ < u} ∩ {ψ | v < g ψ}
  have ho : IsOpen T := (hS.inter (isOpen_lt hz continuous_const)).inter
    (isOpen_lt continuous_const hg)
  have hpos : 0 < haar.real T := ENNReal.toReal_pos
    (ho.measure_pos haar ⟨θ,⟨hθ,h₁⟩,h₄⟩).ne' (measure_ne_top _ _)
  have ha := setIntegral_mono_on (integrable_of_cont hz).integrableOn
    (integrableOn_const (μ:=haar) (measure_ne_top _ _)) ho.measurableSet
    (show ∀ ψ ∈ T, z ψ ≤ u from fun _ h => h.1.2.le)
  have hb := setIntegral_mono_on (integrableOn_const (μ:=haar) (measure_ne_top _ _))
    (integrable_of_cont hg).integrableOn ho.measurableSet
    (show ∀ ψ ∈ T, v ≤ g ψ from fun _ h => h.2.le)
  rw [setIntegral_const,smul_eq_mul] at ha hb
  rw [he T (fun _ y => y.1.1) ho.measurableSet] at hb
  exact (mul_lt_mul_of_pos_left h₃ hpos).not_ge (hb.trans ha)

theorem evaluate {a : ℝ} {s : Samples} {μ : FiniteMeasure Cylinder}
    {f : ℝ →ᵇ ℝ} (hf : Integrable f) (hs : s.obeys a)
    (hu : Tendsto s.u atTop (𝓝 a)) (hr : Tendsto s.roots atTop (𝓝 μ))
    {i j : ℤ} {θ : CircleAngle} (hd : segment a θ i j) :
    signal f μ a θ = pieceTest f a i j θ := by
  have ho : IsOpen {θ | segment a θ i j} :=
    (open_allowed a _ _ hd.1.1).inter ((open_allowed a _ _ hd.2.1.1).inter
      (open_allowed a _ _ hd.2.2.1))
  refine le_antisymm (point_order (signal_cont _ _) (pieceTest_cont _ _ _ _) ho hd ?_)
    (point_order (pieceTest_cont _ _ _ _) (signal_cont _ _) ho hd ?_)
  · exact fun _ h hM => limit_identity s f hs hf hu hr hM fun _ hx => h hx
  · exact fun _ h hM => (limit_identity s f hs hf hu hr hM fun _ hx => h hx).symm

end XXZ.Step70.Angular
end
