import Coupling
import Moving

/-! Vary the anisotropy together with the coupling and the field.
A small change of the interaction coefficient is controlled by the
positive transfer at a real coupling R. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Propagation
open MeasureTheory Set Filter
open scoped Classical Topology

variable {b Δ z θ r : ℝ} {f : H} {μ : ℂ}

set_option maxHeartbeats 850000

abbrev Parameters := ℂ × ℂ × ℂ
abbrev Operator := H →L[ℂ] H
def transfer (p : Parameters) := pairStep p.1 p.2

theorem change_link {a : ℂ} {R : ℝ} (ha : ‖a‖ ≤ R) (D d w : ℂ)
    (h : ‖a*(D-d)‖ ≤ 1) (s t : Triple) :
    ‖link a D w s t - link a d w s t‖ ≤
      2 * ‖a*(D-d)‖ * cost R d w * ‖link R 0 0 s t‖ := by
  by_cases hl : legal s ∧ legal t
  · let x := -(a*(D-d)) * (interaction s t : ℂ)
    have hx : ‖x‖ ≤ ‖a*(D-d)‖ := by
      dsimp [x]
      rw [norm_mul,norm_neg,Complex.norm_real,
        Real.norm_of_nonneg (interaction_range hl.1 hl.2).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (interaction_range hl.1 hl.2).2
    have he : link a D w s t = Complex.exp x * link a d w s t := by
      simp only [link,ite_eq_left hl]
      rw [mul_left_comm,← Complex.exp_add]
      congr 2
      unfold x
      ring
    rw [he,← sub_one_mul,norm_mul,mul_assoc (2 * ‖a*(D-d)‖)]
    exact mul_le_mul ((Complex.norm_exp_sub_one_le (hx.trans h)).trans
      (mul_le_mul_of_nonneg_left hx (by norm_num))) (link_bound_coupling ha d w s t)
      (norm_nonneg _) (by positivity)
  · simp [link,hl]

theorem change_step {a : ℂ} {R : ℝ} (ha : ‖a‖ ≤ R) (D d w : ℂ)
    (h : ‖a*(D-d)‖ ≤ 1) :
    ‖oneStep a D w - oneStep a d w‖ ≤ 2 * ‖a*(D-d)‖ * cost R d w * ‖realStep R 0 0‖ := by
  let c := 2 * ‖a*(D-d)‖ * cost R d w
  have hc : 0 ≤ c := by unfold c cost; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc (norm_nonneg _)) fun g => ?_
  have hup : ‖c • realStep R 0 0 (modulus g)‖ ≤ c * ‖realStep R 0 0‖ * ‖g‖ := by
    rw [norm_smul,Real.norm_of_nonneg hc,mul_assoc c ‖realStep R 0 0‖ ‖g‖]
    exact mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.le_opNorm (realStep R 0 0) (modulus g)).trans_eq (by rw [modulus_norm])) hc
  refine le_trans (Lp.norm_le_norm_of_ae_le ?_) hup
  rw [sub_apply]
  filter_upwards [Lp.coeFn_sub (oneStep a D w g) (oneStep a d w g),
    oneStep_ae a D w g,oneStep_ae a d w g,row_integrable a D w (Lp.memLp g),
    row_integrable a d w (Lp.memLp g),Lp.coeFn_smul c (realStep R 0 0 (modulus g)),
    weighted_norm R 0 0 0 g,weighted_int R 0 0 0 g] with s hs hD hd hi hj hc' hr ht
  rw [hs,Pi.sub_apply,hD,hd,row,row,← integral_sub hi hj,hc',Pi.smul_apply,hr,
    smul_eq_mul,Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((le_abs_self _).trans' ?_)
  rw [← integral_const_mul]
  refine integral_mono (hi.sub hj).norm (ht.norm.const_mul c) fun q => ?_
  simp only [weighted,Complex.ofReal_zero,zero_mul,add_zero,← sub_mul,norm_mul]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (change_link ha D d w h _ _) (norm_nonneg _)

theorem continuous_transfer : Continuous transfer := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  let R := ‖p.2.1‖ + 1
  let u (q : Parameters) := ‖q.2.1*(q.1-p.1)‖
  let c (q : Parameters) := 2 * u q * cost R p.1 q.2.2 * ‖realStep R 0 0‖
  have hu : Continuous u := by unfold u; fun_prop
  have hc : Continuous c := by unfold c cost; fun_prop
  have h0 : c p = 0 := by simp [c,u]
  have ha : ∀ᶠ q : Parameters in 𝓝 p, ‖q.2.1‖ ≤ R :=
    (continuous_snd.fst.norm.continuousAt (x := p)).eventually
      (ge_mem_nhds (lt_add_one _))
  have hd : ∀ᶠ q in 𝓝 p, u q ≤ 1 :=
    (hu.tendsto p).eventually (ge_mem_nhds (by simp [u]))
  have ht : Tendsto (fun q : Parameters => transfer q - pairStep p.1 q.2) (𝓝 p) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto c (𝓝 p) (𝓝 0) by simpa only [h0] using hc.tendsto p)
      (.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [ha,hd] with q hq hq'
    exact change_step hq _ _ _ hq'
  have hpair : ContinuousAt (fun q : Parameters => pairStep p.1 q.2) p :=
    (analytic_pair p.1 p.2).continuousAt.comp continuous_snd.continuousAt
  change Tendsto transfer (𝓝 p) (𝓝 (pairStep p.1 p.2))
  simpa only [sub_add_cancel,zero_add] using ht.add hpair.tendsto

#print axioms change_link
#print axioms change_step
#print axioms continuous_transfer
end XXZ.AnnalsGibbs.Original.Propagation
end
