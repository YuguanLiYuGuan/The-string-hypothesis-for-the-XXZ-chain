import XXZ.PhaseFourDetFixedSelection

/-! Appendix A, Proposition 3.7.  Bound the ordinary Wronskian on the
disc containing λ({|z| = 1}).  Mathlib v4.36.0, Apache-2.0,
Algebra/Polynomial/Derivative.lean (Hughes, Hölzl, Morrison, Wagemaker)
supplies Polynomial.derivative_eval. The sign convention is that of
RingTheory/Polynomial/Wronskian.lean (Baek and Lee). -/

noncomputable section
open Polynomial Finset
namespace XXZ.Paper93B.JN
open Step65.Orbits.Annulus Step65.Orbits.Nodes

variable {k n : ℕ} {P Q : ℂ[X]} {B : ℝ} {z : ℂ}

theorem derivative_value (hd : P.natDegree ≤ k) (hk : k ≤ n)
    (hb : 1 ≤ B) (hz : ‖z‖ ≤ B) :
    ‖P.derivative.eval z‖ ≤ coeffSum P * B^k * n := by
  rw [derivative_eval,Polynomial.sum,coeffSum,Finset.sum_mul,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  have hi' := (le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans hd
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast,mul_right_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) hz _).trans
      (pow_le_pow_right₀ hb ((Nat.sub_le i 1).trans hi'))) (norm_nonneg _))
    (Nat.cast_le.mpr (hi'.trans hk)) (by positivity) (by positivity)

def total (f : Frame) := ((f.n:ℝ)+1)*f.height
def value (f : Frame) := total f * 2^f.n
def wr (f : Frame) := value f * (value f * f.n) + (value f * f.n) * value f

open Frame in
theorem total_control : Controlled Frame.growth total :=
  level ((n_size.cast.add one scale_one).mul height_control)

open Frame in
theorem value_control : Controlled Frame.growth value :=
  total_control.mul (level (n_size.power 2 (by norm_num)))

open Frame in
theorem wr_control : Controlled Frame.growth wr := by
  have hd := value_control.mul (level n_size.cast)
  exact (value_control.mul hd).add (hd.mul value_control) growth_scale

variable (f : Frame)

theorem values (hd : P.natDegree ≤ f.k) (hp : ∀ i, ‖P.coeff i‖ ≤ f.height)
    (hz : ‖z‖ ≤ 2^f.m) :
    ‖P.eval z‖ ≤ value f ∧ ‖P.derivative.eval z‖ ≤ value f * f.n := by
  have hk := (Nat.le_mul_of_pos_right f.k f.positive).trans f.base.bound
  have hb : 1 ≤ (2:ℝ)^f.m := one_le_pow₀ (by norm_num)
  have h : coeffSum P * ((2:ℝ)^f.m)^f.k ≤ value f := by
    rw [←pow_mul,Nat.mul_comm f.m f.k]
    exact mul_le_mul (sum_of_coeff (hd.trans hk) hp) (pow_le_pow_right₀ (by norm_num) f.base.bound)
      (by positivity) (total_control.nonneg f)
  exact ⟨(eval_growth hd hb hz).trans h,(derivative_value hd hk hb hz).trans
    (mul_le_mul_of_nonneg_right h (by positivity))⟩

theorem wronskian_value (hp : P.natDegree ≤ f.k) (hq : Q.natDegree ≤ f.k)
    (ha : ∀ i, ‖P.coeff i‖ ≤ f.height) (hb : ∀ i, ‖Q.coeff i‖ ≤ f.height)
    (hz : ‖z‖ ≤ 2^f.m) : ‖(wronskian P Q).eval z‖ ≤ wr f := by
  obtain ⟨h₁,h₂⟩ := values f hp ha hz
  obtain ⟨h₃,h₄⟩ := values f hq hb hz
  rw [wronskian,eval_sub,eval_mul,eval_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul h₁ h₄ (norm_nonneg _) (value_control.nonneg _))
    (mul_le_mul h₂ h₃ (norm_nonneg _) ((norm_nonneg _).trans h₂))

end XXZ.Paper93B.JN
