import XXZ.PhaseThreeUniformMoment
import XXZ.PhaseThreeUniformNodes

/-! The nodal bound is valid for every unit vector v. In particular,
v may be an eigenvector at a parameter other than the node. -/

noncomputable section
open Matrix Finset Filter Real
namespace XXZ.Step61.Fixed.Uniform
open Step33 Step34 Step37

variable {n : ℕ}

private theorem norm_sq_le {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) * 4 ^ n ≤ exp (2 * n) ^ 2 := by
  rw [← Real.exp_nat_mul, ← Real.log_le_iff_le_exp (by positivity),
    log_mul (by norm_num) (by positivity), log_pow, log_four_eq, Nat.cast_ofNat]
  have hl : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) n),
    show (1 : ℝ) ≤ n by exact_mod_cast hn]


private theorem word_le (n : ℕ) : Fintype.card (Word n) ≤ 4^n := by
  rw [sector_card]
  exact Nat.centralBinom_le_four_pow _

private theorem bad_le (n : ℕ) (t : ℝ) : (Fintype.card (Bad n t) : ℝ) ≤ 4^n := by
  have h : Fintype.card (Bad n t) ≤ 4^n :=
    (Fintype.card_subtype_le (fun j => 1 < |levels n (scale n*t) (1/(2*t)) j|)).trans
      ((Fintype.card_subtype_le (retained (n:=n))).trans (word_le n))
  exact_mod_cast h

variable {ι : Type} [Fintype ι] {k : ℕ} {w : ι ↪ Word n} {hw : ∀ i, initial (w i)}
  {y : Nodes n → ℝ} {e : Fin k → ι → ℤ}

theorem node_bound (hn : 1 ≤ n) (hy : ∀ u, |y u| ≤ 1) (nz : ∀ u, y u ≠ 0)
    (he : SmallFamily n (projections w hw y) e)
    (i : Fin k) (v : Word n → ℝ) (hv : ∑ s, v s^2 ≤ 1) (u : Nodes n) :
    |test v (combination w (e i)) (y u)| ≤ exp (2*n) := by
  classical
  let t := y u
  let a := coefficient (atColumns w hw t) (realVector (e i))
  let p := coefficient (transform n (scale n*t) (1/(2*t))) (restrictWord v)
  let L := levels n (scale n*t) (1/(2*t))
  have ha : ∑ j, a j ^ 2 ≤ 4 ^ n := by
    unfold a
    rw [coefficient_sq _ (columns_orthogonal _ _ _)]
    apply (he.norm_sq i).trans
    exact_mod_cast (Fintype.card_le_of_injective w w.injective).trans (word_le n)
  have hb : ∑ j ∈ univ.filter (fun j => 1 < |L j|), a j ^ 2 ≤
      4 ^ n * exp (-((n : ℝ) ^ 2)) ^ 2 := by
    rw [Finset.sum_subtype (p := fun j => 1 < |L j|) _ (by simp)]
    have hh (j : Bad n t) : |a j.val| ≤ exp (-((n:ℝ)^2)) := (he.coordinates i ⟨u,j⟩).le
    refine le_trans (sum_le_sum (s := univ)
      (fun j _ => sq_le_sq' (abs_le.mp (hh j)).1 (abs_le.mp (hh j)).2)) ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (bad_le n t) (sq_nonneg _)
  have hp : ∑ j, p j^2 ≤ 1 := (restricted_norm_le v).trans hv
  rw [test_at (combination_support w hw _) v]
  simp only [combination_coeff w hw]
  refine abs_le_of_sq_le_sq ?_ (exp_pos _).le
  refine (sum_mul_sq_le_sq_mul_sq univ (fun j => cheb n (L j) * a j) p).trans ?_
  exact (mul_le_of_le_one_right (by positivity) hp).trans
    ((cheb_sum_le _ _ _ (levels_bound hn (hy u) (nz u)) ha hb).trans (norm_sq_le hn))

end XXZ.Step61.Fixed.Uniform
