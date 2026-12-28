import Germ
import ComplexTrace
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Bulk contribution at length n, with n-1 operator factors. -/
noncomputable section
open Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Original
open Gibbs.Bond
set_option maxHeartbeats 850000

def prefactor (b Δ : ℝ) (p : ℂ → ℂ) (n : ℕ) (w : ℂ) : ℂ :=
  complexFreeZ b Δ n w / Complex.exp (n * p w)

structure Expansion (b Δ z : ℝ) (p A : ℂ → ℂ) : Prop where
  reg : AnalyticAt ℂ p (z : ℂ)
  amp : AnalyticAt ℂ A (z : ℂ)
  ne : A z ≠ 0
  real_eq : ∀ᶠ x : ℝ in 𝓝 z, p x = (pressure b Δ x : ℂ)
  est : ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ᶠ w in 𝓝 (z : ℂ), ∀ n : ℕ, 0 < n →
    ‖prefactor b Δ p n w - A w‖ ≤ C * Real.exp (-γ*n)

theorem prefactor_succ (b Δ : ℝ) (t : ℂ → ℂ) (n : ℕ) (w : ℂ) (ht : t w ≠ 0) :
    prefactor b Δ (fun y => Complex.log (t y) - y/2) (n+1) w =
      (t w)⁻¹ * complexLeft b w ((((t w)⁻¹ • oneStep b Δ w)^n) rightEnd) := by
  rw [prefactor, complex_trace, complexPath, mul_sub,Complex.exp_sub,Complex.exp_nat_mul,
    Complex.exp_log ht,smul_pow,_root_.smul_apply,map_smul,smul_eq_mul,
    show -w * ((n+1:ℕ):ℂ) / 2 = -(((n+1:ℕ):ℂ)*(w/2)) by ring,
    Complex.exp_neg,pow_succ,inv_pow]
  have h := Complex.exp_ne_zero (((n+1:ℕ):ℂ)*(w/2))
  field_simp

theorem AnalyticBranch.expansion {b Δ z : ℝ} {t : ℂ → ℂ} {P : ℂ → (H →L[ℂ] H)}
    (h : AnalyticBranch (oneStep b Δ) (z : ℂ) (lambda b Δ z) (leftEnd b z) rightEnd t P)
    (hr : ∀ᶠ x : ℝ in 𝓝 z, t x = (lambda b Δ x : ℂ)) :
    Expansion b Δ z (fun w => Complex.log (t w) - w/2)
      (fun w => (t w)⁻¹ * complexLeft b w (P w rightEnd)) := by
  have hn := h.near.self_of_nhds
  have hi := h.root.inv hn.1
  have hp : t z ∈ Complex.slitPlane := by
    rw [h.center]
    exact Or.inl (lambda_pos b Δ z)
  refine ⟨(h.root.clog hp).sub analyticAt_id.div_const,
    hi.mul (apply_analytic (analytic_left b _) (apply_analytic h.projection analyticAt_const)),
    mul_ne_zero (inv_ne_zero hn.1) ?_,?_,?_⟩
  · rw [complexLeft_real]
    exact hn.2.nonzero
  · filter_upwards [hr] with x hx
    rw [hx, gibbs_pressure, Complex.ofReal_sub,Complex.ofReal_log (lambda_pos _ _ _).le]
    push_cast
    rfl
  obtain ⟨ε,C,γ,hε,hC,hγ,hpow⟩ := h.uniform_power (oneStep_analytic_field b Δ _)
  let W (w : ℂ) := ‖(t w)⁻¹‖ * ‖complexLeft b w‖ * ‖rightEnd‖
  have hW : ContinuousAt W (z : ℂ) :=
    (hi.continuousAt.norm.mul (analytic_left b _).continuousAt.norm).mul continuousAt_const
  have hw : 0 ≤ W z := by unfold W; positivity
  refine ⟨(W z+1)*C*Real.exp γ,γ,by positivity,hγ,?_⟩
  filter_upwards [h.near,Metric.closedBall_mem_nhds (z:ℂ) hε,
    hW.eventually (gt_mem_nhds (lt_add_one (W z)))] with w hw' hball hle
  rintro (_ | n) hn'
  · contradiction
  rw [prefactor_succ b Δ t n w hw'.1,← mul_sub, ← map_sub, ← sub_apply,norm_mul]
  have hpw := hpow w hball n
  calc
    _ ≤ ‖(t w)⁻¹‖ * (‖complexLeft b w‖ * ((C * Real.exp (-γ*n)) * ‖rightEnd‖)) := by
      exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hpw (norm_nonneg _))) (norm_nonneg _))) (norm_nonneg _)
    _ = W w * (C * Real.exp (-γ*n)) := by unfold W; ring
    _ ≤ (W z+1) * (C * Real.exp (-γ*n)) := mul_le_mul_of_nonneg_right
      (le_of_lt hle) (by positivity)
    _ = _ := by
      rw [mul_assoc ((W z+1)*C),← Real.exp_add]
      push_cast
      rw [show γ + -γ * ((n:ℝ)+1) = -γ*n by ring]
      ring

theorem complex_expansion (b Δ z : ℝ) : ∃ p A, Expansion b Δ z p A := by
  obtain ⟨_,_,hb,he⟩ := oneStep_analytic_branch b Δ z
  exact ⟨_,_,hb.expansion he⟩

end XXZ.AnnalsGibbs.Original
