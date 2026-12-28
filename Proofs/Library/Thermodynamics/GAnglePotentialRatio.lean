import XXZ.PhaseFourGAnglePotentialSeries
import XXZ.PhaseFourSiteStripField
import XXZ.PhaseFourFourierIdent
import XXZ.PhaseFourFourierMeasure

/-! Step 70, step70_fusion.md (10), (14) and step70_assignment.md
§3. Subtract angularly constant terms before passing to a limit.
The two polynomial evaluations may have the real coordinate of
a lifted root. Only the actual zeros are excluded. -/
noncomputable section
open Set Real MeasureTheory Polynomial
namespace XXZ.Step70.Angles.Potential
open Fusion Harmonic
attribute [local instance] XXZ.Step70.Harmonic.period

def remainder (p : Cylinder) := logRemainder ‖p.2‖ p.1

def U (μ : Measure Cylinder) (x : ℝ) (θ : CircleAngle) :=
  -(∫ w, remainder ((x,θ)-w) ∂μ)/2

theorem cos_norm (θ : ℝ) : cos ‖(θ:CircleAngle)‖ = cos θ := by
  rw [AddCircle.norm_eq,cos_abs,cos_sub_int_mul_two_pi]

theorem remainder_coe (x θ : ℝ) : remainder (x,θ) = |x|/2-cylinderLog x θ := by
  simp only [remainder,logRemainder,cylinderLog,cos_norm]

theorem remainder_pi (x : ℝ) (θ : CircleAngle) :
    remainder (x,θ) = logRemainder (π-π*(‖θ-(π:CircleAngle)‖/π)) x := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective θ
  change remainder (x,(u:CircleAngle)) = logRemainder (π-π*(‖(u:CircleAngle)-(π:CircleAngle)‖/π)) x
  rw [remainder_coe,← AddCircle.coe_sub,mul_div_cancel₀ _ pi_ne_zero,
    logRemainder,cylinderLog,cylinderLog,cos_pi_sub,cos_norm,cos_sub_pi,neg_neg]

theorem cylinderLog_nonzero {x θ : ℝ} (hx : cylinderSinh x θ ≠ 0) :
    cylinderLog x θ = log 4/2+log ‖cylinderSinh x θ‖ := by
  rw [cylinderLog,cylinderSinh_norm,
    log_mul (by norm_num) (pow_ne_zero _ (norm_ne_zero_iff.mpr hx)),log_pow,Nat.cast_ofNat]
  ring

theorem divide_root {x y : ℝ} {θ ψ : CircleAngle} (h : cylinder x θ - cylinder y ψ ≠ 0) :
    log ‖cylinder x θ - cylinder y ψ‖ =
      (|x-y|+|x+y|)/2-log 4-remainder ((x,θ)-(y,ψ))-remainder ((x,θ)-(-(y,ψ))) := by
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective θ
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective ψ
  have he : cylinder x t - cylinder y u =
      cylinderSinh (x-y) (t-u)*cylinderSinh (x+y) (t+u) := by
    rw [cylinder_coe,cylinder_coe]
    change detX x t - detX y u = _
    rw [detX,detX,diff_sinh_sq,cylinderSinh,cylinderSinh]
    push_cast
    congr 2 <;> ring
  change cylinder x t - cylinder y u ≠ 0 at h
  rw [he] at h
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp h
  change log ‖cylinder x t - cylinder y u‖ = (|x-y|+|x+y|)/2-log 4-
    remainder ((x,(t:CircleAngle))-(y,(u:CircleAngle)))-
    remainder ((x,(t:CircleAngle))-(-(y,(u:CircleAngle))))
  rw [he,norm_mul,log_mul (norm_ne_zero_iff.mpr h1) (norm_ne_zero_iff.mpr h2),
    sub_neg_eq_add]
  change _ = (|x-y|+|x+y|)/2-log 4-remainder (x-y,(t:CircleAngle)-(u:CircleAngle))-
    remainder (x+y,(t:CircleAngle)+(u:CircleAngle))
  rw [← AddCircle.coe_sub,← AddCircle.coe_add,remainder_coe,remainder_coe,
    cylinderLog_nonzero h1,cylinderLog_nonzero h2]
  ring

theorem pair {x : ℝ} {θ : CircleAngle} {z : ℂ} (h : cylinder x θ-z ≠ 0) :
    log ‖cylinder x θ-z‖ =
      (|x-(pointOf z).1|+|x+(pointOf z).1|)/2-log 4 -
      remainder ((x,θ)-pointOf z)-remainder ((x,θ)-(-pointOf z)) := by
  have he := divide_root (x:=x) (y:=(pointOf z).1) (θ:=θ) (ψ:=(pointOf z).2)
    (by rwa [point_spec])
  rw [point_spec] at he
  exact he

variable {P : ℂ[X]} {x : ℝ} {θ ψ : CircleAngle}

theorem log_single (hp : P.Monic) (h : single P x θ ≠ 0) :
    log ‖single P x θ‖ =
      (P.roots.map (fun z => (|x-(pointOf z).1|+|x+(pointOf z).1|)/2-log 4)).sum -
      ((lifts P).map (fun w => remainder ((x,θ)-w))).sum := by
  have hn (z : ℂ) (hz : z ∈ P.roots) : cylinder x θ-z ≠ 0 := by
    intro he
    apply h
    rw [single,sub_eq_zero.mp he]
    exact ((mem_roots hp.ne_zero).mp hz)
  have he : log ‖single P x θ‖ =
      (P.roots.map fun z => log ‖cylinder x θ-z‖).sum := by
    rw [single,(IsAlgClosed.splits _).eval_eq_prod_roots_of_monic hp,
      Arithmetic.log_norm_multiset_prod]
    · simp
    intro hz
    obtain ⟨z,hz,he⟩ := Multiset.mem_map.mp hz
    exact hn z hz he
  rw [he]
  unfold Harmonic.lifts
  generalize P.roots = s at hn ⊢
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have he' := pair (hn z (Multiset.mem_cons_self _ _))
    have hi := ih (fun u hu => hn u (Multiset.mem_cons_of_mem hu))
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.cons_bind,Multiset.map_add,
      Multiset.sum_add,Multiset.insert_eq_cons,Multiset.map_singleton,Multiset.sum_singleton]
    simp only [Multiset.insert_eq_cons] at hi
    linarith

theorem difference (n : ℕ) (hp : P.Monic)
    (hθ : single P x θ ≠ 0) (hψ : single P x ψ ≠ 0) :
    rlog n (single P x θ) - rlog n (single P x ψ) =
      U (empirical n (lifts P)) x θ - U (empirical n (lifts P)) x ψ := by
  rw [rlog,rlog,log_single hp hθ,log_single hp hψ,U,U,empirical_eval,empirical_eval,
    smul_eq_mul,smul_eq_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def value (n : ℕ) (μ : Measure Cylinder) (x a : ℝ) (θ : CircleAngle) :=
  rlog n (source n x θ) - U μ x (θ-((π*a:ℝ):CircleAngle)) -
    U μ x (θ+((π*a:ℝ):CircleAngle))

theorem actual_difference (n : ℕ) (hp : P.Monic) (a : ℝ) (i j : ℤ)
    (hi : (physical n P x a θ).Regular i) (hj : (physical n P x a θ).Regular j) :
    rlog n ((physical n P x a θ).Y i) - rlog n ((physical n P x a θ).Y j) =
      value n (empirical n (lifts P)) x a (θ+i • turn a) -
      value n (empirical n (lifts P)) x a (θ+j • turn a) := by
  obtain ⟨hi1,hi2,hi3⟩ := hi
  obtain ⟨hj1,hj2,hj3⟩ := hj
  rw [physical_l] at hi1 hj1
  rw [physical_r] at hi2 hj2
  rw [physical_h] at hi3 hj3
  have h1 := difference n hp hi1 hj1
  have h2 := difference n hp hi2 hj2
  simp only [Data.Y,physical_l,physical_r,physical_h,rlog,value,norm_div,norm_mul,
    log_div (norm_ne_zero_iff.mpr hi3)
      (mul_ne_zero (norm_ne_zero_iff.mpr hi1) (norm_ne_zero_iff.mpr hi2)),
    log_div (norm_ne_zero_iff.mpr hj3)
      (mul_ne_zero (norm_ne_zero_iff.mpr hj1) (norm_ne_zero_iff.mpr hj2)),
    log_mul (norm_ne_zero_iff.mpr hi1) (norm_ne_zero_iff.mpr hi2),
    log_mul (norm_ne_zero_iff.mpr hj1) (norm_ne_zero_iff.mpr hj2)]
  unfold rlog at h1 h2
  linear_combination -h1 - h2

end XXZ.Step70.Angles.Potential
end

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology
namespace XXZ.Step70.Angles.Potential
open Fusion Harmonic
attribute [local instance] XXZ.Step70.Harmonic.period

def level (μ : Measure Cylinder) (x a : ℝ) (θ : CircleAngle) :=
  log ((cosh x-cos ‖θ‖)/2) - U μ x (θ-((π*a:ℝ):CircleAngle)) -
    U μ x (θ+((π*a:ℝ):CircleAngle))

theorem cylinder_log (x : ℝ) (θ : CircleAngle) :
    log ‖cylinder x θ‖ = log ((cosh x-cos ‖θ‖)/2) := by
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective θ
  change log ‖cylinder x t‖ = log ((cosh x-cos ‖(t:CircleAngle)‖)/2)
  rw [cylinder_coe,cylinder_size,cos_norm]

theorem wave_bounds {x l M : ℝ} (hx : x ∈ Icc l M) (θ : CircleAngle) :
    exp l-1 ≤ ‖wave x θ - 1‖ ∧ ‖wave x θ-1‖ ≤ exp M + 1 ∧
    exp l-1 ≤ ‖wave x θ + 1‖ ∧ ‖wave x θ+1‖ ≤ exp M + 1 := by
  have h1 := norm_sub_norm_le (wave x θ) 1
  have h2 := norm_sub_le (wave x θ) 1
  have h3 := norm_sub_norm_le (wave x θ) (-1)
  have h4 := norm_add_le (wave x θ) 1
  rw [sub_neg_eq_add,norm_neg] at h3
  rw [wave_norm,norm_one] at h1 h2 h3 h4
  have hl := exp_le_exp.mpr hx.1
  have hu := exp_le_exp.mpr hx.2
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩


theorem source_uniform {l M ε : ℝ} (hl : 0 < l) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc l M, ∀ θ : CircleAngle,
      |rlog n (source n x θ) - log ((cosh x-cos ‖θ‖)/2)| < ε := by
  let B := log (exp M+1)-log (exp l-1)
  have ht : Tendsto (fun n : ℕ => B/(2*n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
  filter_upwards [ht.eventually_lt_const hε,eventually_gt_atTop 0] with n hn hp x hx θ
  have hv : 0 < 2*(n:ℝ) := by positivity
  have h0 : 0 < exp l-1 := sub_pos.mpr (one_lt_exp_iff.mpr hl)
  obtain ⟨h1,h2,h3,h4⟩ := wave_bounds hx θ
  have h5 : |log ‖wave x θ-1‖ - log ‖wave x θ+1‖| ≤ B := by
    have hA := log_le_log h0 h1
    have hB := log_le_log (h0.trans_le h1) h2
    have hC := log_le_log h0 h3
    have hD := log_le_log (h0.trans_le h3) h4
    unfold B
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hu : cylinder x θ ≠ 0 := by
    intro he
    have h := source_ne (hl.trans_le hx.1).ne' 1 θ
    simp [source,he] at h
  rw [rlog,source,norm_mul,norm_div,norm_pow,← cylinder_log,
    log_mul (div_pos (h0.trans_le h1) (h0.trans_le h3)).ne'
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hu)),
    log_div (h0.trans_le h1).ne' (h0.trans_le h3).ne',log_pow,
    Nat.cast_mul,Nat.cast_ofNat,add_div,mul_div_cancel_left₀ _ hv.ne',
    add_sub_cancel_right,abs_div,abs_of_pos hv]
  exact (div_le_div_of_nonneg_right h5 hv.le).trans_lt hn

end XXZ.Step70.Angles.Potential
end
