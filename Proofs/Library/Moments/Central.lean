import Mathlib
import XXZ.Step33Real

/-! The central binomial estimate behind the wall histogram. `wall_binomial_bound` has the same
statement as in the v4.19 project. There its proof called `Step22.Gap.Short.binomial`
(`Step22ShortCost.lean`) and `centralBinom_sq_mul_le_sixteen_pow` (`RadiusGrowth.lean`), whose
files bring in several hundred modules. The two elementary inductions are reproduced here
instead, and `binomial` is stated directly for `(2*n).choose n`. -/
namespace XXZ.Step33

/-- Copied from `RadiusGrowth.lean`. -/
private theorem centralBinom_sq_mul_le_sixteen_pow (n : ℕ) :
    n.centralBinom^2*(3*n+1) ≤ 16^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (n+1)^2)
    calc
      (n+1)^2*(n.succ.centralBinom^2*(3*n.succ+1)) =
          ((n+1)*n.succ.centralBinom)^2*(3*(n+1)+1) := by simp only [Nat.succ_eq_add_one]; ring
      _ = (2*(2*n+1)*n.centralBinom)^2*(3*(n+1)+1) := by rw [Nat.succ_mul_centralBinom_succ]
      _ ≤ (n+1)^2*16*(n.centralBinom^2*(3*n+1)) := by
        nlinarith only [Nat.zero_le (n*n.centralBinom^2)]
      _ ≤ (n+1)^2*16*16^n := Nat.mul_le_mul_left _ ih
      _ = (n+1)^2*16^n.succ := by rw [pow_succ (16:ℕ) n]; ring

/-- Copied from `Step22ShortCost.lean`. -/
private theorem square (n : ℕ) (hn : 0 < n) :
    ((4:ℝ)^n)^2 ≤ 4*n*(n.centralBinom:ℝ)^2 := by
  induction n,hn using Nat.le_induction with
  | base => norm_num [Nat.centralBinom,Nat.choose]
  | succ n hn ih =>
    have e := congrArg (fun x : ℕ => (x:ℝ)) (Nat.succ_mul_centralBinom_succ n)
    push_cast at e ⊢
    have p : 0 < (n:ℝ)+1 := by positivity
    have u := mul_le_mul_of_nonneg_right ih
      (show (0:ℝ) ≤ 16*((n:ℝ)+1) by positivity)
    have v := congrArg (fun y : ℝ => y^2) e
    try dsimp only at v
    rw [pow_succ]
    apply le_of_mul_le_mul_left _ p
    linear_combination u - 4*v + 16*sq_nonneg (n.centralBinom:ℝ)

/-- `Step22.Gap.Short.binomial` with `labelCount n n` already rewritten as `(2*n).choose n`. -/
private theorem binomial (n : ℕ) (hn : 0 < n) :
    (4:ℝ)^n ≤ ((2*n).choose n : ℝ) * (2*Real.sqrt (2*(n:ℝ))) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  change _ ≤ (n.centralBinom:ℝ)^2*(2^2*(2*(n:ℝ)))
  apply (square n hn).trans
  nlinarith [show 0 ≤ (n:ℝ)*(n.centralBinom:ℝ)^2 by positivity]

private theorem choose_square (n i : ℕ) :
    (n.choose i : ℝ)^2 * ((n:ℝ)+1) ≤ 4^(n+1) := by
  let j := (n+1)/2
  have h₁ : n ≤ 2*j := by dsimp [j]; omega
  have h₂ : 2*j ≤ n+1 := by dsimp [j]; omega
  have hc := (Nat.choose_le_choose i h₁).trans (Nat.choose_le_centralBinom _ _)
  have h : (n.choose i)^2 * (n+1) ≤ 4^(n+1) := by
    calc
      _ ≤ j.centralBinom^2*(3*j+1) := by gcongr; omega
      _ ≤ 16^j := centralBinom_sq_mul_le_sixteen_pow j
      _ = 4^(2*j) := by rw [pow_mul]; norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h₂
  exact_mod_cast h

theorem wall_binomial_bound (n i j : ℕ) :
    2 * ((n.choose i : ℕ) : ℝ) * (n.choose j : ℝ) ≤
      16 * dimR (n+1) / Real.sqrt (2 * ((n+1 : ℕ) : ℝ)) := by
  have h := binomial (n+1) (by omega)
  change (4:ℝ)^(n+1) ≤ dimR (n+1) * (2 * Real.sqrt (2 * (↑(n+1 : ℕ):ℝ))) at h
  have hs := Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2 * (↑(n+1 : ℕ):ℝ))
  have hd : 0 ≤ dimR (n+1) := by unfold dimR; positivity
  apply (le_div_iff₀ (by positivity)).2
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Real.sqrt (2 * (↑(n+1 : ℕ):ℝ)))
  rw [mul_assoc, ← sq, hs]
  push_cast at h ⊢
  have h' := mul_nonneg (sq_nonneg ((n.choose i : ℝ) - (n.choose j : ℝ)))
    (show (0:ℝ) ≤ n+1 by positivity)
  have h'' : 0 ≤ dimR (n+1) * Real.sqrt (2 * ((n:ℝ)+1)) := mul_nonneg hd (by positivity)
  linarith only [choose_square n i, choose_square n j, h, h', h'']

end XXZ.Step33
