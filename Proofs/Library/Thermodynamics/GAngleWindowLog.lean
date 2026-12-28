import XXZ.PhaseFourGAngleWindowCount

/-! Step 70, step70_det.md §4.2 (11). Integrate the counting estimate
against dr/r. Using the square root of distance makes the linear part
of the counting estimate constant after division by r. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace XXZ.Step70.Angles

variable {ι κ : Type*} {I : Finset ι} {a b d : ℝ}

private theorem integral_log_cut (ha : 0 < a) (hb : 0 < b) (hd : a ≤ d) :
    (∫ t in Ioc a b, (Ioi d).indicator (fun t : ℝ => t⁻¹) t) =
    max (log (b/d)) 0 := by
  have hp := ha.trans_le hd
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_comm,Ioc_inter_Ioi,max_eq_right hd]
  rcases le_total d b with h|h
  · rw [← intervalIntegral.integral_of_le h,integral_inv_of_pos hp hb,
      max_eq_left (log_nonneg ((one_le_div hp).mpr h))]
  · rw [Ioc_eq_empty_of_le h,setIntegral_empty,
      max_eq_right (log_nonpos (div_nonneg hb.le hp.le) ((div_le_one hp).mpr h))]

theorem log_sum_of_count {f : ι → ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hf : ∀ i ∈ I, a ≤ f i) {A B : ℝ}
    (hc : ∀ t ∈ Ioc a b, ((I.filter fun i => f i < t).card:ℝ) ≤ A*t+B) :
    (∑ i ∈ I, max (log (b/f i)) 0) ≤ A*(b-a)+B*log (b/a) := by
  have hb := ha.trans_le hab
  have hi : Integrable (fun t : ℝ => t⁻¹) (volume.restrict (Ioc a b)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    refine intervalIntegral.intervalIntegrable_inv (f:=fun x => x) ?_ continuousOn_id
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact (ha.trans_le hx.1).ne'
  let F (i : ι) := (Ioi (f i)).indicator (fun t : ℝ => t⁻¹)
  have hF (i : ι) (_ : i ∈ I) : Integrable (F i) (volume.restrict (Ioc a b)) :=
    hi.indicator measurableSet_Ioi
  have he : (∫ t in Ioc a b, ∑ i ∈ I, F i t) = ∑ i ∈ I, max (log (b/f i)) 0 := by
    rw [integral_finsetSum I hF]
    exact Finset.sum_congr rfl fun i hi => integral_log_cut ha hb (hf i hi)
  have hG : Integrable (fun _ => A) (volume.restrict (Ioc a b)) := integrable_const _
  have hg : (∫ t in Ioc a b, A+B*t⁻¹) = A*(b-a)+B*log (b/a) := by
    rw [integral_add hG (hi.const_mul B),integral_const_mul,← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_const,smul_eq_mul,← intervalIntegral.integral_of_le hab,
      integral_inv_of_pos ha hb]
    ring
  rw [← he,← hg]
  refine integral_mono_ae (integrable_finsetSum I hF) (hG.add (hi.const_mul B)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hp := ha.trans ht.1
  have heq : (∑ i ∈ I, F i t) = ((I.filter fun i => f i < t).card:ℝ)*t⁻¹ := by
    simp only [F,indicator,mem_Ioi,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rw [heq]
  exact (mul_le_mul_of_nonneg_right (hc t ht) (inv_nonneg.mpr hp.le)).trans_eq
    (by rw [add_mul,mul_assoc,mul_inv_cancel₀ hp.ne',mul_one])

def logCut (ε d : ℝ) := max (log (ε/d)) 0

theorem logCut_sqrt (hε : 0 < a) (hd : 0 < d) : logCut a d = 2*logCut (√a) (√d) := by
  rw [logCut,logCut,← sqrt_div hε.le,log_sqrt (by positivity),
    mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),mul_zero,mul_div_cancel₀ _ (by norm_num)]

variable [Fintype κ] {label : ι → κ} {x : ι → ℝ} {K ε : ℝ}

theorem Spaced.logCut_sum (h : Spaced I label x K) (hK : 0 ≤ K)
    (hx : ∀ i ∈ I, 0 ≤ x i) (ha : 0 ≤ a) (θ : ι → ℝ) (ψ : ℝ)
    (hd : 0 < d) (hd' : d ≤ 1) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hsep : ∀ i ∈ I, d ≤ ‖detX (x i) (θ i) - detX a ψ‖) :
    (∑ i ∈ I, logCut ε ‖detX (x i) (θ i) - detX a ψ‖) ≤
    (Fintype.card κ:ℝ) * (8*K*√ε + log (1/d)) := by
  have hlog := log_nonneg ((one_le_div hd).mpr hd')
  by_cases hde : ε < d
  · have hz : ∀ i ∈ I, logCut ε ‖detX (x i) (θ i) - detX a ψ‖ = 0 := by
      intro i hi
      have hp := hd.trans_le (hsep i hi)
      exact max_eq_right (log_nonpos (by positivity)
        ((div_le_one hp).mpr (hde.le.trans (hsep i hi))))
    rw [Finset.sum_eq_zero hz]
    positivity
  have hde' := le_of_not_gt hde
  have hR (r : ℝ) (hr : r ∈ Ioc (√d) (√ε)) :
      ((I.filter fun i => rootRadius x θ a ψ i < r).card:ℝ) ≤
        (Fintype.card κ:ℝ)*(4*K)*r+(Fintype.card κ:ℝ) :=
    (h.count_roots hK hx ha ((sqrt_nonneg _).trans hr.1.le) θ ψ).trans_eq (by ring)
  have hi := log_sum_of_count (sqrt_pos.mpr hd) (sqrt_le_sqrt hde')
    (fun i hi => sqrt_le_sqrt (hsep i hi)) hR
  have he : (∑ i ∈ I, logCut ε ‖detX (x i) (θ i) - detX a ψ‖) =
      2*(∑ i ∈ I, max (log (√ε / rootRadius x θ a ψ i)) 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => logCut_sqrt hε (hd.trans_le (hsep i hi))
  rw [he]
  have hlo : log (√ε / √d) ≤ log (1/d) / 2 := by
    rw [← sqrt_div hε.le,log_sqrt (by positivity)]
    exact div_le_div_of_nonneg_right
      (log_le_log (by positivity) (div_le_div_of_nonneg_right hε' hd.le)) (by norm_num)
  have hb := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (Fintype.card κ))
  have hu : 0 ≤ (Fintype.card κ:ℝ)*K*√d := by positivity
  unfold rootRadius
  linarith

theorem Spaced.logCut_chain (h : Spaced I label x K) (hK : 0 ≤ K)
    (hx : ∀ i ∈ I, 0 ≤ x i) (ha : 0 ≤ a) (θ : ι → ℝ) (ψ : ℝ)
    {n : ℕ} (hn : 1 ≤ n) {C : ℕ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hsep : ∀ i ∈ I, 1/(n:ℝ)^C ≤ ‖detX (x i) (θ i) - detX a ψ‖) :
    (∑ i ∈ I, logCut ε ‖detX (x i) (θ i) - detX a ψ‖) / n ≤
    (Fintype.card κ:ℝ) * (8*K/n*√ε + C*log n/n) := by
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hd := one_le_pow₀ hp (n:=C)
  have ht := h.logCut_sum hK hx ha θ ψ (by positivity : (0:ℝ)<1/(n:ℝ)^C)
    (div_le_self zero_le_one hd) hε hε' hsep
  rw [one_div_one_div,Real.log_pow] at ht
  exact (div_le_div_of_nonneg_right ht (Nat.cast_nonneg n)).trans_eq (by ring)

end XXZ.Step70.Angles
