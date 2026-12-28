import XXZ.PhaseFourGAngleWindowLog

/-! Step 70, step70_det.md §5.1. Normalizing by max(1,‖ζ‖)
removes the growth of a remote unselected root. The finite estimate
keeps the distance cutoff and applies even at equal real coordinates. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace XXZ.Step70.Angles

def rootScale (ζ : ℂ) := max 1 ‖ζ‖
def normalizedLog (w ζ : ℂ) := log (‖w-ζ‖ / rootScale ζ)

theorem rootScale_bound {x : ℝ} (hx : 0 ≤ x) (θ : ℝ) : rootScale (detX x θ) ≤ exp x := by
  have h := (detX_dist hx le_rfl θ 0).2
  simp only [show detX 0 0 = 0 by simp [detX],sub_zero,add_zero] at h
  exact max_le (one_le_exp_iff.mpr hx) h

theorem normalizedLog_bound {w ζ : ℂ} {x : ℝ} (hw : rootScale w ≤ exp x)
    (h : 0 < ‖w-ζ‖) : |normalizedLog w ζ| ≤ log 2 + x + logMinus ‖w-ζ‖ := by
  have hw' : ‖w‖ ≤ exp x := (le_max_right _ _).trans hw
  have hx : 1 ≤ exp x := (le_max_left _ _).trans hw
  have hζ : 1 ≤ rootScale ζ := le_max_left _ _
  have hp : 0 < rootScale ζ := zero_lt_one.trans_le hζ
  have hu : ‖w-ζ‖ ≤ 2*exp x * rootScale ζ := by
    have h1 := mul_le_mul_of_nonneg_left hζ (exp_pos x).le
    have h2 := mul_le_mul_of_nonneg_right hx hp.le
    have h3 : ‖ζ‖ ≤ rootScale ζ := le_max_right _ _
    linarith [norm_sub_le w ζ]
  have hl : rootScale ζ ≤ 2*exp x * max 1 ‖w-ζ‖ := by
    have h1 := mul_le_mul_of_nonneg_left (le_max_left 1 ‖w-ζ‖) (exp_pos x).le
    have h2 := mul_le_mul_of_nonneg_right hx (show 0 ≤ max 1 ‖w-ζ‖ by positivity)
    have h3 := le_max_right (1:ℝ) ‖w-ζ‖
    have h4 := norm_sub_norm_le ζ w
    rw [norm_sub_rev] at h4
    apply max_le <;> linarith
  have hu' := log_le_log h hu
  have hl' := log_le_log hp hl
  rw [log_mul (by positivity) hp.ne',log_mul (by norm_num) (exp_pos x).ne',log_exp] at hu'
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (exp_pos x).ne',log_exp] at hl'
  have hmax : log (max 1 ‖w-ζ‖) = log ‖w-ζ‖ + logMinus ‖w-ζ‖ := by
    rw [logMinus,abs_of_pos h]
    rcases le_total (1:ℝ) ‖w-ζ‖ with h'|h'
    · rw [max_eq_right h',max_eq_right (neg_nonpos.mpr (log_nonneg h')),add_zero]
    · rw [max_eq_left h',max_eq_left (neg_nonneg.mpr (log_nonpos h.le h')),log_one]
      ring
  rw [normalizedLog,log_div h.ne' hp.ne',abs_le]
  constructor <;> linarith [logMinus_nonneg ‖w-ζ‖]

theorem detX_logMinus {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hne : x ≠ y) (θ ψ : ℝ) :
    logMinus ‖detX x θ - detX y ψ‖ ≤ log 4 + 2*logMinus (x-y) := by
  have h0 := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hh := (detX_dist hx hy θ ψ).1
  have hl := log_le_log (by positivity) hh
  rw [log_div (by positivity) (by norm_num),log_pow,Nat.cast_ofNat] at hl
  rw [logMinus,abs_of_nonneg (norm_nonneg _)]
  have hm : -log |x-y| ≤ logMinus (x-y) := le_max_left _ _
  exact max_le (by linarith) (add_nonneg (log_nonneg (by norm_num))
    (mul_nonneg (by norm_num) (logMinus_nonneg _)))

theorem normalizedLog_detX {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hne : x ≠ y) (θ ψ : ℝ) :
    |normalizedLog (detX x θ) (detX y ψ)| ≤ log 2 + log 4 + x + 2*logMinus (x-y) := by
  have h0 := abs_pos.mpr (sub_ne_zero.mpr hne)
  have h := normalizedLog_bound (rootScale_bound hx θ)
    (lt_of_lt_of_le (by positivity) (detX_dist hx hy θ ψ).1)
  linarith [detX_logMinus hx hy hne θ ψ]

theorem logMinus_cut {ε d : ℝ} (hd : 0 < d) (hε : 0 < ε) (he : ε ≤ 1) :
    logMinus d ≤ log (1/ε) + logCut ε d := by
  rw [logMinus,abs_of_pos hd,logCut,log_div hε.ne' hd.ne',one_div,log_inv]
  exact max_le (by linarith [le_max_left (log ε-log d) 0])
    (add_nonneg (neg_nonneg.mpr (log_nonpos hε.le he)) (le_max_right _ _))

variable {ι κ : Type*} [Fintype κ] {I : Finset ι} {label : ι → κ} {x : ι → ℝ} {K a ε : ℝ}

theorem Spaced.normalizedLog_sum (h : Spaced I label x K) (hK : 0 ≤ K)
    (hx : ∀ i ∈ I, 0 ≤ x i) (ha : 0 ≤ a) (θ : ι → ℝ) (ψ : ℝ)
    {n : ℕ} (hn : 1 ≤ n) {C : ℕ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hsep : ∀ i ∈ I, 1/(n:ℝ)^C ≤ ‖detX (x i) (θ i) - detX a ψ‖) :
    (∑ i ∈ I, |normalizedLog (detX (x i) (θ i)) (detX a ψ)|) / n ≤
    (∑ i ∈ I, (log 2 + x i + log (1/ε))) / n +
      (Fintype.card κ:ℝ) * (8*K/n*√ε + C*log n/n) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl := h.logCut_chain hK hx ha θ ψ hn hε hε' hsep
  refine le_trans ?_ (add_le_add le_rfl hl)
  rw [← add_div,← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i hi => ?_) hp.le
  have hd := lt_of_lt_of_le (by positivity) (hsep i hi)
  exact (normalizedLog_bound (rootScale_bound (hx i hi) (θ i)) hd).trans
    (by linarith [logMinus_cut hd hε hε'])

/-- Any prescribed truncation error can be attained, uniformly over
all admissible points and angles at all sufficiently large sizes. -/
theorem logCut_uniform (κ : Type*) [Fintype κ] {d : ℝ} (hd : 0 < d) (C : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (I : Finset ι) (label : ι → κ) (x θ : ι → ℝ) (a ψ : ℝ),
        Spaced I label x (2*n/d) → (∀ i ∈ I, 0 ≤ x i) → 0 ≤ a →
        (∀ i ∈ I, 1/(n:ℝ)^C ≤ ‖detX (x i) (θ i) - detX a ψ‖) →
        (∑ i ∈ I, logCut ε ‖detX (x i) (θ i) - detX a ψ‖) / n < δ := by
  have ht : Tendsto (fun ε : ℝ => (Fintype.card κ:ℝ)*(16/d)*√ε) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sqrt_zero,mul_zero] using
      ((continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul
        ((Fintype.card κ:ℝ)*(16/d))
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 := nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨ε,hε,he,hb⟩ := (hpos.and (hsmall.and (ht.eventually (gt_mem_nhds hδ)))).exists
  refine ⟨ε,hε,he.le,?_⟩
  have hu : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,pow_one,one_mul,add_zero] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have hv : Tendsto (fun n : ℕ => (Fintype.card κ:ℝ)*(16/d*√ε+C*(log n/n)))
      atTop (𝓝 ((Fintype.card κ:ℝ)*(16/d)*√ε)) := by
    simpa only [mul_zero,add_zero,mul_assoc] using
      ((hu.const_mul (C:ℝ)).const_add (16/d*√ε)).const_mul (Fintype.card κ:ℝ)
  filter_upwards [eventually_ge_atTop 1,hv.eventually (gt_mem_nhds hb)] with n hn hh I L x θ a ψ h hx ha hs
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  refine lt_of_le_of_lt (h.logCut_chain (by positivity) hx ha θ ψ hn hε he.le hs) ?_
  have heq : 8*(2*(n:ℝ)/d)/n = 16/d := by field_simp; ring
  rw [heq,mul_div_assoc]
  exact hh

end XXZ.Step70.Angles
