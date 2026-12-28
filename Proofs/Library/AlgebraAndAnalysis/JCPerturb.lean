import XXZ.Paper93BCentreCoordinates
import XXZ.PhaseFourDetOrbitDenominator
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Proposition 3.7, Appendix A.  Stability under changes in the two
coefficient blocks.  The common-root criterion over ℂ is
Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed, from Kenny Lau's
Mathlib/FieldTheory/IsAlgClosed/Basic.lean (Apache-2.0, mathlib4 v4.36.0,
fc4f59e577feb1a4956671bc04ac18aaaf8cd842). -/

noncomputable section
open Polynomial Finset Real
namespace XXZ.Paper93B.JC
open Step61.Auxiliary Step65.Orbits.Annulus
open Step65.Orbits.Nodes (first_eq second_eq lower_coeff)

variable {k n : ℕ} {c : ℝ}

theorem eval_bound {p : ℂ[X]} {ε : ℝ} (hd : p.natDegree ≤ k)
    (h : ∀ i, ‖p.coeff i‖ ≤ ε) (z : ℂ) :
    ‖p.eval z‖ ≤ ((k:ℝ)+1)*ε*(max 1 ‖z‖)^k := by
  refine (eval_growth hd (le_max_left _ _) (le_max_right _ _)).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  change p.sum (fun _ a => ‖a‖) ≤ _
  rw [sum_over_range' _ (by simp) (k+1) (Nat.lt_succ_of_le hd)]
  apply le_trans (b:=∑ _ ∈ range (k+1), ε)
  · exact sum_le_sum fun i _ => h i
  simp

theorem eval_changes (x y : Values k 0) (z : ℂ) :
    ‖(first y).eval z - (first x).eval z‖ +
      ‖(second ordinary y).eval z - (second ordinary x).eval z‖ ≤
      2*((k:ℝ)+1)*‖y-x‖*(max 1 ‖z‖)^k := by
  rw [← eval_sub,← eval_sub,mul_assoc 2,mul_assoc 2,two_mul]
  apply add_le_add
  · refine eval_bound ((natDegree_sub_le _ _).trans
      (max_le (Centre.auxiliary_first y).natDegree_eq.le
        (Centre.auxiliary_first x).natDegree_eq.le)) ?_ z
    intro i
    rw [coeff_sub,first_eq,first_eq,Step61.Chart.monic_coeff,Step61.Chart.monic_coeff]
    by_cases hi : i < k
    · simp [hi]
      exact norm_le_pi_norm (y-x) (.inl ⟨i,hi⟩)
    simp [hi]
  · refine eval_bound ((natDegree_sub_le _ _).trans
      (max_le (natDegree_le_of_degree_le (Centre.auxiliary_second y).le)
        (natDegree_le_of_degree_le (Centre.auxiliary_second x).le))) ?_ z
    intro i
    rw [coeff_sub,second_eq,second_eq,lower_coeff,lower_coeff]
    by_cases hi : i < k
    · simp [hi]
      exact norm_le_pi_norm (y-x) (.inr ⟨i,hi⟩)
    simp [hi]

theorem coprime_of_change {x y : Values k 0} {ε : ℝ}
    (h : ∀ z : ℂ, ε * (max 1 ‖z‖)^k ≤
      ‖(first x).eval z‖ + ‖(second ordinary x).eval z‖)
    (hy : 2*((k:ℝ)+1)*‖y-x‖ < ε) :
    IsCoprime (first y) (second ordinary y) := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
  intro z
  by_contra! hz
  have hp : (first y).eval z = 0 := by simpa using hz.1
  have hs : (second ordinary y).eval z = 0 := by simpa using hz.2
  have he := eval_changes x y z
  rw [hp,hs,zero_sub,zero_sub,norm_neg,norm_neg] at he
  exact (mul_lt_mul_of_pos_right hy (by positivity : 0 < (max 1 ‖z‖)^k)).not_ge
    ((h z).trans he)

theorem radius (hn : 1 ≤ n) (hk : k ≤ n) (hc : 0 ≤ c)
    {r : ℝ} (hr : r ≤ exp (-(2*(2+c))*n*log (2*n))) :
    2*((k:ℝ)+1)*r < exp (-c*n) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk
  have h₂ : 2 < exp n := exp_one_gt_two.trans_le (exp_le_exp.mpr hn')
  have he : 2*((k:ℝ)+1) < exp (2*n) := by
    rw [two_mul (n:ℝ),exp_add]
    exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg h₂ ((add_le_add_left hk' 1).trans (add_one_le_exp _))
      (by positivity) (exp_pos _).le
  have hl : 1/2 ≤ log (2*n) := by
    refine le_trans ?_ (log_le_log (by norm_num : (0:ℝ) < 2) (by linarith))
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    exact h
  refine (mul_le_mul_of_nonneg_left hr (by positivity)).trans_lt
    ((mul_lt_mul_of_pos_right he (exp_pos _)).trans_le ?_)
  rw [←exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*(2+c)*n)]

end XXZ.Paper93B.JC
