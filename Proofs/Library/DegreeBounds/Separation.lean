import Mathlib
import XXZ.Step37Defs
import XXZ.Step37Pairs

/-! Step 37. Separation of the groups at the free point.

At the free point the eigenvalue of the transfer matrix on the Slater determinant with mode
word `w` is a common factor times `∏ a ∈ w.val, mu t (node p a)`, where
`mu t y = (1 + s y)/(1 - s y)` and `s = sOf t = t/(1+t²)`.

* `sOf_abs_le`, `one_sub_sOf_mul_pos`, `one_add_sOf_mul_pos`, `mu_pos`, `mu_neg_mul`: the factor
  `mu t y` is positive for `|y| < 2`, and the factors of opposite nodes cancel.
* `prod_mu_singles`: the product over a word depends only on its singles.
* `exists_separating`: one rational `t` separates all groups, that is, the products over two
  words agree only when the words have the same singles. `sep_eventually_separating` says that
  every `t = 1/(N+2)` with `N` large has this property.

Auxiliary declarations carry the prefix `sep_`. -/
noncomputable section
open Finset Real Polynomial
namespace XXZ.Step37
open Step33 Step34 Step34.Modes Step36

variable {n : ℕ}

/-! ### The one-mode factor -/

theorem sOf_abs_le (t : ℝ) : |sOf t| ≤ 1/2 := by
  have h : (0:ℝ) < 1 + t ^ 2 := by positivity
  unfold sOf
  rw [abs_le]
  constructor
  · rw [le_div_iff₀ h]
    nlinarith [sq_nonneg (t + 1)]
  · rw [div_le_iff₀ h]
    nlinarith [sq_nonneg (t - 1)]

/-- `|s y| < 1` for `|y| < 2`. -/
theorem sep_abs_sOf_mul_lt (t y : ℝ) (hy : |y| < 2) : |sOf t * y| < 1 := by
  have h1 := sOf_abs_le t
  have h2 : |sOf t| * |y| ≤ 1/2 * |y| := mul_le_mul_of_nonneg_right h1 (abs_nonneg y)
  rw [abs_mul]
  linarith

theorem one_sub_sOf_mul_pos (t y : ℝ) (hy : |y| < 2) : 0 < 1 - sOf t * y := by
  have h := (abs_lt.mp (sep_abs_sOf_mul_lt t y hy)).2
  linarith

theorem one_add_sOf_mul_pos (t y : ℝ) (hy : |y| < 2) : 0 < 1 + sOf t * y := by
  have h := (abs_lt.mp (sep_abs_sOf_mul_lt t y hy)).1
  linarith

theorem mu_pos (t y : ℝ) (hy : |y| < 2) : 0 < mu t y :=
  div_pos (one_add_sOf_mul_pos t y hy) (one_sub_sOf_mul_pos t y hy)

theorem mu_neg_mul (t y : ℝ) (hy : |y| < 2) : mu t (-y) * mu t y = 1 := by
  have h1 : 1 - sOf t * y ≠ 0 := (one_sub_sOf_mul_pos t y hy).ne'
  have h2 : 1 + sOf t * y ≠ 0 := (one_add_sOf_mul_pos t y hy).ne'
  unfold mu
  rw [mul_neg, ← sub_eq_add_neg, sub_neg_eq_add, div_mul_div_comm,
    mul_comm (1 - sOf t * y) (1 + sOf t * y), div_self (mul_ne_zero h2 h1)]

/-- `mu t y` at the node of a label. -/
theorem sep_mu_node_pos (p : Pairing n) (t : ℝ) (a : Fin (2*n)) : 0 < mu t (node p a) :=
  mu_pos t (node p a) (node_abs_lt p a)

/-- The factors of the two labels of a pair cancel. -/
theorem sep_mu_partner (p : Pairing n) (t : ℝ) (a : Fin (2*n)) :
    mu t (node p (partner p a)) * mu t (node p a) = 1 := by
  rw [node_partner]
  exact mu_neg_mul t (node p a) (node_abs_lt p a)

/-- The factors of the two labels of the pair `i` cancel. -/
theorem sep_mu_pair (p : Pairing n) (t : ℝ) (i : Fin n) :
    mu t (node p (p (i, true))) * mu t (node p (p (i, false))) = 1 := by
  rw [← partner_false p i]
  exact sep_mu_partner p t (p (i, false))

theorem prod_mu_singles (p : Pairing n) (t : ℝ) (w : Word n) :
    ∏ a ∈ w.val, mu t (node p a) = ∏ a ∈ singles p w, mu t (node p a) := by
  have h : ∏ i ∈ doubles p w, (mu t (node p (p (i, true))) * mu t (node p (p (i, false)))) = 1 :=
    Finset.prod_eq_one fun i _ => sep_mu_pair p t i
  have h2 := prod_word p w (fun a => mu t (node p a))
  rw [h2]
  exact (congrArg (fun x => (∏ a ∈ singles p w, mu t (node p a)) * x) h).trans (mul_one _)

/-- The product over a set of labels is positive. -/
theorem sep_prod_mu_pos (p : Pairing n) (t : ℝ) (S : Finset (Fin (2*n))) :
    0 < ∏ a ∈ S, mu t (node p a) :=
  Finset.prod_pos fun a _ => sep_mu_node_pos p t a

/-- Words with the same singles have the same product. -/
theorem sep_prod_mu_congr (p : Pairing n) (t : ℝ) {w w' : Word n}
    (h : singles p w = singles p w') :
    ∏ a ∈ w.val, mu t (node p a) = ∏ a ∈ w'.val, mu t (node p a) := by
  rw [prod_mu_singles, prod_mu_singles, h]

/-! ### The separating polynomial -/

/-- The polynomial in `s` whose vanishing expresses that the products of the factors
`(1 + s y)/(1 - s y)` over the two sets of labels agree. -/
def sep_Q (p : Pairing n) (S S' : Finset (Fin (2*n))) : ℝ[X] :=
  (∏ a ∈ S, (1 + C (node p a) * X)) * (∏ a ∈ S', (1 - C (node p a) * X))
    - (∏ a ∈ S', (1 + C (node p a) * X)) * (∏ a ∈ S, (1 - C (node p a) * X))

theorem sep_Q_eval (p : Pairing n) (S S' : Finset (Fin (2*n))) (x : ℝ) :
    (sep_Q p S S').eval x =
      (∏ a ∈ S, (1 + node p a * x)) * (∏ a ∈ S', (1 - node p a * x))
        - (∏ a ∈ S', (1 + node p a * x)) * (∏ a ∈ S, (1 - node p a * x)) := by
  unfold sep_Q
  simp only [eval_sub, eval_mul, eval_prod, eval_add, eval_one, eval_C, eval_X]

theorem sep_Q_swap (p : Pairing n) (S S' : Finset (Fin (2*n))) :
    sep_Q p S' S = - sep_Q p S S' := by
  unfold sep_Q
  ring

/-- The singles of a word contain no pair of partners. -/
theorem sep_singles_partner (p : Pairing n) (w : Word n) :
    ∀ b ∈ singles p w, partner p b ∉ singles p w := fun b hb h =>
  ((mem_singles p w b).mp hb).2 ((mem_singles p w _).mp h).1

/-- A label of `S` outside `S'` gives a point where `sep_Q` does not vanish. -/
theorem sep_Q_eval_ne_zero (p : Pairing n) {S S' : Finset (Fin (2*n))}
    (hS : ∀ b ∈ S, partner p b ∉ S) {a : Fin (2*n)} (ha : a ∈ S) (ha' : a ∉ S') :
    (sep_Q p S S').eval (-(node p a)⁻¹) ≠ 0 := by
  have hna : node p a ≠ 0 := node_ne_zero p a
  have h0 : ∏ b ∈ S, (1 + node p b * -(node p a)⁻¹) = 0 := by
    refine Finset.prod_eq_zero ha ?_
    rw [mul_neg, mul_inv_cancel₀ hna, add_neg_cancel]
  rw [sep_Q_eval, h0, zero_mul, zero_sub, neg_ne_zero]
  refine mul_ne_zero ?_ ?_
  · refine Finset.prod_ne_zero_iff.mpr fun b hb h => ?_
    have h1 : node p b * (node p a)⁻¹ = 1 := by
      rw [mul_neg] at h
      linarith
    have h2 : node p b = node p a :=
      calc node p b = node p b * (node p a)⁻¹ * node p a := (inv_mul_cancel_right₀ hna _).symm
        _ = node p a := by rw [h1, one_mul]
    have h3 : b = a := node_injective p h2
    exact ha' (h3 ▸ hb)
  · refine Finset.prod_ne_zero_iff.mpr fun b hb h => ?_
    have h1 : node p b * (node p a)⁻¹ = -1 := by
      rw [mul_neg] at h
      linarith
    have h2 : node p b = node p (partner p a) :=
      calc node p b = node p b * (node p a)⁻¹ * node p a := (inv_mul_cancel_right₀ hna _).symm
        _ = -node p a := by rw [h1, neg_one_mul]
        _ = node p (partner p a) := (node_partner p a).symm
    have h3 : b = partner p a := node_injective p h2
    exact hS a ha (h3 ▸ hb)

/-- `sep_Q` does not vanish identically for two different sets without pairs of partners. -/
theorem sep_Q_ne_zero (p : Pairing n) {S S' : Finset (Fin (2*n))}
    (hS : ∀ b ∈ S, partner p b ∉ S) (hS' : ∀ b ∈ S', partner p b ∉ S') (h : S ≠ S') :
    sep_Q p S S' ≠ 0 := by
  have hex : ∃ a, (a ∈ S ∧ a ∉ S') ∨ (a ∈ S' ∧ a ∉ S) := by
    by_contra hcon
    apply h
    ext a
    constructor
    · intro ha
      by_contra ha'
      exact hcon ⟨a, Or.inl ⟨ha, ha'⟩⟩
    · intro ha
      by_contra ha'
      exact hcon ⟨a, Or.inr ⟨ha, ha'⟩⟩
  obtain ⟨a, ha | ha⟩ := hex
  · intro hQ
    have h1 := sep_Q_eval_ne_zero p hS ha.1 ha.2
    rw [hQ, eval_zero] at h1
    exact h1 rfl
  · intro hQ
    have h1 := sep_Q_eval_ne_zero p hS' ha.1 ha.2
    rw [sep_Q_swap, hQ, neg_zero, eval_zero] at h1
    exact h1 rfl

/-- The products of the factors `mu` over two sets of labels agree only at a root of
`sep_Q`. -/
theorem sep_Q_eval_eq_zero (p : Pairing n) (t : ℝ) (S S' : Finset (Fin (2*n)))
    (h : ∏ a ∈ S, mu t (node p a) = ∏ a ∈ S', mu t (node p a)) :
    (sep_Q p S S').eval (sOf t) = 0 := by
  have hden : ∀ T : Finset (Fin (2*n)), (∏ a ∈ T, (1 - node p a * sOf t)) ≠ 0 := by
    intro T
    refine Finset.prod_ne_zero_iff.mpr fun a _ => ?_
    rw [mul_comm]
    exact (one_sub_sOf_mul_pos t (node p a) (node_abs_lt p a)).ne'
  have hmu : ∀ T : Finset (Fin (2*n)), ∏ a ∈ T, mu t (node p a) =
      (∏ a ∈ T, (1 + node p a * sOf t)) / ∏ a ∈ T, (1 - node p a * sOf t) := by
    intro T
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    unfold mu
    rw [mul_comm]
  rw [hmu S, hmu S', div_eq_div_iff (hden S) (hden S')] at h
  rw [sep_Q_eval, h, sub_self]

/-- The product of the polynomials `sep_Q` over the pairs of words with different singles. -/
def sep_P (p : Pairing n) : ℝ[X] :=
  ∏ w : Word n, ∏ w' : Word n,
    if singles p w = singles p w' then 1 else sep_Q p (singles p w) (singles p w')

theorem sep_P_ne_zero (p : Pairing n) : sep_P p ≠ 0 := by
  unfold sep_P
  refine Finset.prod_ne_zero_iff.mpr fun w _ => Finset.prod_ne_zero_iff.mpr fun w' _ => ?_
  by_cases h : singles p w = singles p w'
  · rw [ite_eq_left h]
    exact one_ne_zero
  · rw [ite_eq_right h]
    exact sep_Q_ne_zero p (sep_singles_partner p w) (sep_singles_partner p w') h

/-- Away from the roots of `sep_P`, the products over two words agree only when the words have
the same singles. -/
theorem sep_P_eval (p : Pairing n) {t : ℝ} (ht : (sep_P p).eval (sOf t) ≠ 0) {w w' : Word n}
    (h : ∏ a ∈ w.val, mu t (node p a) = ∏ a ∈ w'.val, mu t (node p a)) :
    singles p w = singles p w' := by
  by_contra hne
  apply ht
  unfold sep_P
  rw [eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ w) ?_
  rw [eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ w') ?_
  rw [ite_eq_right hne]
  rw [prod_mu_singles, prod_mu_singles] at h
  exact sep_Q_eval_eq_zero p t _ _ h

/-! ### A separating rational parameter -/

/-- `t ↦ t/(1+t²)` is injective on `(0, 1)`. -/
theorem sep_sOf_inj {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (h : sOf a = sOf b) : a = b := by
  have hpa : (1:ℝ) + a ^ 2 ≠ 0 := by positivity
  have hpb : (1:ℝ) + b ^ 2 ≠ 0 := by positivity
  unfold sOf at h
  rw [div_eq_div_iff hpa hpb] at h
  have h2 : (a - b) * (1 - a * b) = 0 := by linear_combination h
  have h3 : a * b < 1 := by nlinarith [mul_pos (sub_pos.mpr ha1) hb]
  rcases mul_eq_zero.mp h2 with h4 | h4
  · linarith
  · linarith

theorem sep_seq_mem (N : ℕ) : 0 < 1 / ((N:ℝ) + 2) ∧ 1 / ((N:ℝ) + 2) ≤ 1 / 2 := by
  have hN : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  have hN2 : (0:ℝ) < (N:ℝ) + 2 := by linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ hN2 two_pos]
  linarith

/-- The values `sOf (1/(N+2))` are pairwise distinct. -/
theorem sep_seq_injective : Function.Injective fun N : ℕ => sOf (1 / ((N:ℝ) + 2)) := by
  intro N M h
  have h' : sOf (1 / ((N:ℝ) + 2)) = sOf (1 / ((M:ℝ) + 2)) := h
  have hN : (0:ℝ) < (N:ℝ) + 2 := by positivity
  have hM : (0:ℝ) < (M:ℝ) + 2 := by positivity
  have h2 := sep_sOf_inj (sep_seq_mem N).1 (by linarith [(sep_seq_mem N).2])
    (sep_seq_mem M).1 (by linarith [(sep_seq_mem M).2]) h'
  rw [div_eq_div_iff hN.ne' hM.ne'] at h2
  have h3 : (N:ℝ) = (M:ℝ) := by linarith
  exact_mod_cast h3

/-- For all large `N`, the number `sOf (1/(N+2))` is not a root of `sep_P`. -/
theorem sep_eventually_ne_zero (p : Pairing n) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (sep_P p).eval (sOf (1 / ((N:ℝ) + 2))) ≠ 0 := by
  have hfin : ((fun N : ℕ => sOf (1 / ((N:ℝ) + 2))) ⁻¹' {x | IsRoot (sep_P p) x}).Finite :=
    Set.Finite.preimage sep_seq_injective.injOn (finite_setOfPred_isRoot (sep_P_ne_zero p))
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨M + 1, fun N hN h0 => ?_⟩
  have h1 : N ≤ M := hM h0
  omega

/-- For all large `N`, the parameter `t = 1/(N+2)` separates the groups. -/
theorem sep_eventually_separating (p : Pairing n) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ w w' : Word n,
      (∏ a ∈ w.val, mu (1 / ((N:ℝ) + 2)) (node p a)) =
        (∏ a ∈ w'.val, mu (1 / ((N:ℝ) + 2)) (node p a)) →
      singles p w = singles p w' := by
  obtain ⟨N₀, h⟩ := sep_eventually_ne_zero p
  exact ⟨N₀, fun N hN w w' hw => sep_P_eval p (h N hN) hw⟩

/-- A rational `t` with `0 < t ≤ 1/2` that separates the groups: the products over two words
agree exactly when the words have the same singles. -/
theorem sep_exists_separating_pos (p : Pairing n) : ∃ t : ℚ, 0 < t ∧ t ≤ 1/2 ∧
    ∀ w w' : Word n,
      (∏ a ∈ w.val, mu (t : ℝ) (node p a)) = (∏ a ∈ w'.val, mu (t : ℝ) (node p a)) ↔
        singles p w = singles p w' := by
  obtain ⟨N₀, h⟩ := sep_eventually_separating p
  have ht : ((1 / ((N₀:ℚ) + 2) : ℚ) : ℝ) = 1 / ((N₀:ℝ) + 2) := by push_cast; rfl
  have hN : (0:ℚ) ≤ (N₀:ℚ) := Nat.cast_nonneg N₀
  have hN2 : (0:ℚ) < (N₀:ℚ) + 2 := by linarith
  refine ⟨1 / ((N₀:ℚ) + 2), by positivity, ?_, fun w w' => ⟨fun hw => ?_, fun hs => ?_⟩⟩
  · rw [div_le_div_iff₀ hN2 two_pos]
    linarith
  · rw [ht] at hw
    exact h N₀ le_rfl w w' hw
  · exact sep_prod_mu_congr p _ hs

theorem exists_separating (p : Pairing n) : ∃ t : ℚ, ∀ w w' : Word n,
    (∏ a ∈ w.val, mu (t : ℝ) (node p a)) = (∏ a ∈ w'.val, mu (t : ℝ) (node p a)) →
      singles p w = singles p w' := by
  obtain ⟨t, -, -, h⟩ := sep_exists_separating_pos p
  exact ⟨t, fun w w' hw => (h w w').mp hw⟩

end XXZ.Step37
