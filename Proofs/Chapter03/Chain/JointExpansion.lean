import Coupling
import LocalPressure
import Prefactor
import CLTSector
import LocalCLT

/-! Joint analytic dependence on the coupling and the field.
The anisotropy is held fixed, and both complex variables are allowed
to vary throughout the same neighbourhood, independently of length. -/
noncomputable section
open Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Original
open Gibbs Gibbs.Bond Product
set_option maxHeartbeats 1100000

abbrev Params := ℂ × ℂ

def pairTrace (Δ : ℝ) (L : ℕ) (u : Params) : ℂ :=
  Complex.exp (-u.2 * L / 2) *
    pairLeft u ((pairStep Δ u ^ (L-1)) rightEnd)

theorem eval_pair {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {f : Params → E →L[ℂ] G}
    {v : Params → E} {z : Params} (hf : AnalyticAt ℂ f z) (hv : AnalyticAt ℂ v z) :
    AnalyticAt ℂ (fun w => f w (v w)) z :=
  ((ContinuousLinearMap.id ℂ (E →L[ℂ] G)).analyticAt_bilinear _).comp₂ hf hv

theorem pairTrace_analytic (Δ : ℝ) (L : ℕ) (u : Params) :
    AnalyticAt ℂ (pairTrace Δ L) u := by
  refine AnalyticAt.mul (show AnalyticAt ℂ (fun v : Params =>
    Complex.exp (-v.2 * L / 2)) u from
      (((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt u).neg.mul analyticAt_const).div_const.cexp') ?_
  exact eval_pair (analytic_pairLeft u)
    (eval_pair ((analytic_pair Δ u).pow (L-1)) analyticAt_const)

theorem pairTrace_real (b Δ : ℝ) (L : ℕ) (hL : 0 < L) (w : ℂ) :
    pairTrace Δ L (b,w) = complexFreeZ b Δ L w := by
  cases L with
  | zero => contradiction
  | succ n =>
    rw [pairTrace,complex_trace,complexPath,Nat.add_sub_cancel]
    simp only [pairLeft,pairStep,left_read]

def pairRatio (Δ : ℝ) (p : Params → ℂ) (n : ℕ) (w : Params) : ℂ :=
  pairTrace Δ n w / Complex.exp (n * p w)

structure JointExpansion (b Δ z : ℝ) (p A : Params → ℂ) : Prop where
  reg : AnalyticAt ℂ p (b,z)
  amp : AnalyticAt ℂ A (b,z)
  ne : A (b,z) ≠ 0
  real_eq : ∀ᶠ r : ℝ × ℝ in 𝓝 (b,z), p (r.1,r.2) = (pressure r.1 Δ r.2 : ℂ)
  est : ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ᶠ w in 𝓝 ((b:ℂ),(z:ℂ)), ∀ n : ℕ, 0 < n →
    ‖pairRatio Δ p n w - A w‖ ≤ C * Real.exp (-γ*n)

theorem pairRatio_succ (Δ : ℝ) (t : Params → ℂ) (n : ℕ) (w : Params) (ht : t w ≠ 0) :
    pairRatio Δ (fun y => Complex.log (t y) - y.2/2) (n+1) w =
      (t w)⁻¹ * pairLeft w ((((t w)⁻¹ • pairStep Δ w)^n) rightEnd) := by
  rw [pairRatio, pairTrace,Nat.add_sub_cancel, mul_sub,Complex.exp_sub,Complex.exp_nat_mul,
    Complex.exp_log ht,smul_pow,_root_.smul_apply,map_smul,smul_eq_mul,
    show -w.2 * ((n+1:ℕ):ℂ) / 2 = -(((n+1:ℕ):ℂ)*(w.2/2)) by ring,
    Complex.exp_neg,pow_succ,inv_pow]
  have h := Complex.exp_ne_zero (((n+1:ℕ):ℂ)*(w.2/2))
  field_simp

theorem joint_expansion (b Δ z : ℝ) : ∃ p A, JointExpansion b Δ z p A := by
  obtain ⟨t,P,h,hr⟩ := pair_branch b Δ z
  refine ⟨fun v => Complex.log (t v) - v.2/2,
    fun v => (t v)⁻¹ * pairLeft v (P v rightEnd),?_⟩
  have hn := h.near.self_of_nhds
  have hi := h.root.inv hn.1
  have hp : t (b,z) ∈ Complex.slitPlane := by
    rw [h.center]
    exact Or.inl (lambda_pos b Δ z)
  refine ⟨(h.root.clog hp).sub ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).div_const,
    hi.mul (eval_pair (analytic_pairLeft _) (eval_pair h.projection analyticAt_const)),
    mul_ne_zero (inv_ne_zero hn.1) ?_,?_,?_⟩
  · simp only [pairLeft,pairStep,left_read,complexLeft_real]
    exact hn.2.nonzero
  · filter_upwards [hr] with x hx
    rw [hx, gibbs_pressure, Complex.ofReal_sub,Complex.ofReal_log (lambda_pos _ _ _).le]
    push_cast
    rfl
  obtain ⟨ε,C,γ,hε,hC,hγ,hpow⟩ := h.uniform_power (analytic_pair Δ _)
  let W (w : Params) := ‖(t w)⁻¹‖ * ‖pairLeft w‖ * ‖rightEnd‖
  have hW : ContinuousAt W ((b:ℂ),(z:ℂ)) :=
    (hi.continuousAt.norm.mul (analytic_pairLeft _).continuousAt.norm).mul continuousAt_const
  have hw : 0 ≤ W (b,z) := by unfold W; positivity
  refine ⟨(W (b,z)+1)*C*Real.exp γ,γ,by positivity,hγ,?_⟩
  filter_upwards [h.near,Metric.closedBall_mem_nhds ((b:ℂ),(z:ℂ)) hε,
    hW.eventually (gt_mem_nhds (lt_add_one (W (b,z))))] with w hw' hball hle
  rintro (_ | n) hn'
  · contradiction
  rw [pairRatio_succ Δ t n w hw'.1,← mul_sub, ← map_sub, ← sub_apply,norm_mul]
  have hpw := hpow w hball n
  calc
    _ ≤ ‖(t w)⁻¹‖ * (‖pairLeft w‖ * ((C * Real.exp (-γ*n)) * ‖rightEnd‖)) := by
      exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hpw (norm_nonneg _))) (norm_nonneg _))) (norm_nonneg _)
    _ = W w * (C * Real.exp (-γ*n)) := by unfold W; ring
    _ ≤ (W (b,z)+1) * (C * Real.exp (-γ*n)) := mul_le_mul_of_nonneg_right
      (le_of_lt hle) (by positivity)
    _ = _ := by
      rw [mul_assoc ((W (b,z)+1)*C),← Real.exp_add]
      push_cast
      rw [show γ + -γ * ((n:ℝ)+1) = -γ*n by ring]
      ring

theorem JointExpansion.real_amplitude {b Δ z : ℝ} {p A : Params → ℂ}
    (h : JointExpansion b Δ z p A) : ∃ a : ℝ, 0 < a ∧ A (b,z) = (a : ℂ) := by
  have hc : AnalyticAt ℂ (fun w : ℂ => ((b:ℂ),w)) (z : ℂ) :=
    by fun_prop
  have hd : Continuous (fun y : ℝ => (b,y)) := continuous_const.prodMk continuous_id
  have hf : Expansion b Δ z (fun w => p (b,w)) (fun w => A (b,w)) := by
    refine ⟨h.reg.comp_of_eq hc rfl,h.amp.comp_of_eq hc rfl,h.ne,(hd.tendsto z).eventually h.real_eq,?_⟩
    obtain ⟨C,γ,hC,hγ,he⟩ := h.est
    refine ⟨C,γ,hC,hγ,?_⟩
    filter_upwards [hc.continuousAt.eventually he] with w hw n hn
    simpa only [prefactor,pairRatio,pairTrace_real _ _ _ hn] using hw n hn
  exact hf.amplitude_pos

end XXZ.AnnalsGibbs.Original
