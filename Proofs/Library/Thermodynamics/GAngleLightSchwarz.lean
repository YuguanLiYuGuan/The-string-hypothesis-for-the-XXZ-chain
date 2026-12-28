import XXZ.PhaseFourGAngleLightLocal
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Schwarz

/-! Step 70, step70_fusion.md §7 and step70_assignment.md §2.
When f has no zeros on a disc and the normalized logarithm of its
modulus is bounded by K, apply Schwarz's lemma to the branch
exp((log f(z) − log f(x))/n). Its derivative at x is f'(x)/(n f(x)).
This bounds the derivative uniformly in the chain length. -/
noncomputable section
open Real Set Metric
namespace XXZ.Step70.Angles.Potential

variable {n : ℕ} {x : ℂ} {r K : ℝ} {f : ℂ → ℂ}

theorem logDeriv_bound_of_log {L : ℂ → ℂ} (hn : 0 < n) (hr : 0 < r)
    (hL : ∀ z ∈ ball x r, HasDerivAt L (logDeriv f z) z ∧ Complex.exp (L z) = f z)
    (hb : ∀ z ∈ ball x r, LogBound n K f z) :
    ‖logDeriv f x‖ / (n:ℝ) ≤ (exp (2*K)+1)/r := by
  let G (z : ℂ) := Complex.exp ((L z-L x)/(n:ℂ))
  have hG (z : ℂ) (hz : z ∈ ball x r) :
      HasDerivAt G (G z * (logDeriv f z/(n:ℂ))) z :=
    (((hL z hz).1.sub_const (L x)).div_const (n:ℂ)).cexp
  have hb' (z : ℂ) (hz : z ∈ ball x r) : |(L z).re| ≤ K*n := by
    have he := (hb z hz).bound
    rwa [←(hL z hz).2,Complex.norm_exp,log_exp] at he
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have he : G x = 1 := by simp [G]
  have hm : MapsTo G (ball x r) (closedBall (G x) (exp (2*K)+1)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    apply (norm_sub_le _ _).trans
    rw [he,norm_one]
    refine add_le_add_left ?_ _
    unfold G
    rw [Complex.norm_exp,exp_le_exp,← Complex.ofReal_natCast,
      Complex.div_ofReal_re,Complex.sub_re,div_le_iff₀ hn']
    linarith [(abs_le.mp (hb' z hz)).2,(abs_le.mp (hb' x (mem_ball_self hr))).1]
  have hd : DifferentiableOn ℂ G (ball x r) := fun z hz =>
    (hG z hz).differentiableAt.differentiableWithinAt
  have hh := Complex.norm_deriv_le_div_of_mapsTo_ball hd hm hr
  rwa [(hG x (mem_ball_self hr)).deriv,he,one_mul,norm_div,Complex.norm_natCast] at hh

theorem scale_bound_of_log {L : ℂ → ℂ}
    (hL : ∀ z ∈ ball x r, HasDerivAt L (logDeriv f z) z ∧ Complex.exp (L z) = f z)
    {σ : ℝ} (hs : σ = 1 ∨ σ = -1) (hn : 0 < n) (hr : 0 < r)
    (hb : ∀ z ∈ ball x r, LogBound n K f z) :
    ‖(-Complex.I)*(σ:ℂ)*logDeriv f x/(2*π*(n:ℝ))‖ ≤ ((exp (2*K)+1)/r)/(2*π) := by
  have he : |σ| = 1 := by rcases hs with rfl|rfl <;> norm_num
  have h0 : 0 < (2:ℝ)*π := by positivity
  rw [norm_div,norm_mul,norm_mul,norm_neg,Complex.norm_I,Complex.norm_real,
    Real.norm_eq_abs,he,one_mul,one_mul,
    show (2:ℂ)*π*(n:ℝ)=((2*π*(n:ℝ):ℝ):ℂ) by simp,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),mul_comm (2*π:ℝ),←div_div]
  exact div_le_div_of_nonneg_right (logDeriv_bound_of_log hn hr hL hb) h0.le

end XXZ.Step70.Angles.Potential
end
