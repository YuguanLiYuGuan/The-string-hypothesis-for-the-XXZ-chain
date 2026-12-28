import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Trigonometric

/-! Step 69 §7, an elementary bound before the single-item
asymptotics. The real part is restricted to a compact interval
away from zero. The imaginary parts and the angle are arbitrary. -/
noncomputable section
open Complex Matrix Finset
namespace XXZ.Step61.Site.Fusion

variable {n : ℕ} {v : ℂ} {L K : ℝ}

theorem both_upper (h : |v.re| ≤ L) :
    ‖sinh v‖ ≤ Real.exp L ∧ ‖cosh v‖ ≤ Real.exp L := by
  have h₁ : ‖exp v‖ ≤ Real.exp L := by
    rw [norm_exp]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans h)
  have h₂ : ‖exp (-v)‖ ≤ Real.exp L := by
    rw [norm_exp,neg_re]; exact Real.exp_le_exp.mpr ((neg_le_abs _).trans h)
  unfold cosh sinh
  rw [norm_div,norm_div,norm_ofNat]
  constructor
  · linarith [norm_sub_le (exp v) (exp (-v))]
  linarith [norm_add_le (exp v) (exp (-v))]

theorem both_lower (v : ℂ) :
    |v.re|/2 ≤ ‖sinh v‖ ∧ |v.re|/2 ≤ ‖cosh v‖ := by
  have h (u : ℂ) (hu : 0≤u.re) : u.re/2 ≤ ‖sinh u‖ ∧ u.re/2 ≤ ‖cosh u‖ := by
    have h₁ : u.re+1 ≤ ‖exp u‖ := by rw [norm_exp];exact Real.add_one_le_exp _
    have h₂ : ‖exp (-u)‖ ≤ 1 := by
      rw [norm_exp,neg_re];exact Real.exp_le_one_iff.mpr (by linarith)
    unfold sinh cosh
    rw [norm_div,norm_div,norm_ofNat]
    constructor
    · linarith [norm_sub_norm_le (exp u) (exp (-u))]
    have he := norm_sub_norm_le (exp u) (-exp (-u))
    rw [norm_neg,sub_neg_eq_add] at he
    linarith
  rcases le_total 0 v.re with he|he
  · simpa [abs_of_nonneg he] using h v he
  simpa [abs_of_nonpos he] using h (-v) (by simp [he])

theorem absorb_trace (M : ℕ) (hn : 0<n) (hK : 2≤K) :
    K^3*((M+1:ℝ)*((2*K^2)^(2*n)*((K^2)^(2+2*n)*((2*K^2)^(2*n)*1)))) ≤
      Real.exp ((Real.log (M+1:ℝ)+23*Real.log K)*n) := by
  have hk : 0<K := by linarith
  have h : 2*K^2 ≤ K^3 := by
    rw [pow_succ' K 2]
    exact mul_le_mul_of_nonneg_right hK (sq_nonneg _)
  calc
    _ ≤ K^3*((M+1:ℝ)*((K^3)^(2*n)*((K^2)^(2+2*n)*((K^3)^(2*n)*1)))) := by gcongr
    _ ≤ _ := by
      conv_lhs =>
        rw [←Real.exp_log hk,←Real.exp_log (by positivity : 0<(M+1:ℝ))]
      simp only [mul_one,←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp]
      push_cast
      have h₀ := Real.log_nonneg (show 1≤K by linarith)
      have h₁ := Real.log_nonneg (show (1:ℝ)≤M+1 by simp)
      have h₂ : (1:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith

end XXZ.Step61.Site.Fusion
end
