import XXZ.Step37Compound

/-! Section 3 of step61_rank.md. A choice of a singletons fixes their
unsigned nodes and one sign for each node. The odd exponents come first.
The even exponents are listed in decreasing order so that the exponent
zero, when present, occurs only in the last column. -/

noncomputable section
namespace XXZ.Step61.Fixed.Sign
open Step37
variable {n a : ℕ}

abbrev Pattern (n a : ℕ) := Sector n a × (Fin a → Bool)
abbrev Index (n a : ℕ) :=
  Σ j : Fin (a+1), Sector n j.val × Sector (n-j.val) (a-j.val)

def value (y : Fin n → ℝ) (s : Pattern n a) (i : Fin a) : ℝ :=
  (if s.2 i then 1 else -1) * y (cmp_ord s.1 i)

def slots (j : Fin (a+1)) : Fin j.val ⊕ Fin (a-j.val) ≃ Fin a :=
  (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt))))

def degree (q : Index n a) (k : Fin a) : ℕ :=
  Sum.elim (fun i => 2 * (cmp_ord q.2.1 i).val + 1)
    (fun i => 2 * (cmp_ord q.2.2 i).val) ((slots q.1).symm k)

theorem degree_odd (q : Index n a) (i : Fin q.1.val) :
    degree q (slots q.1 (.inl i)) = 2 * (cmp_ord q.2.1 i).val + 1 := by
  rw [degree, Equiv.symm_apply_apply]
  rfl

theorem degree_even (q : Index n a) (i : Fin (a-q.1.val)) :
    degree q (slots q.1 (.inr i)) = 2 * (cmp_ord q.2.2 i).val := by
  rw [degree, Equiv.symm_apply_apply]
  rfl

def entry (y : Fin n → ℝ) (s : Pattern n a) (q : Index n a) : ℝ :=
  (Matrix.of fun i k : Fin a => value y s i ^ degree q k).det

end XXZ.Step61.Fixed.Sign
