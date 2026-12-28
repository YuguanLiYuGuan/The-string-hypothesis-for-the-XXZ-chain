import XXZ.PhaseThreeFibre
import XXZ.PhaseThreeLow

/-! Step 61, count §§2 and 4.2. For unequal degrees the variable
at position p in the second group is A, not the coefficient of X^p.
For equal degrees A=1 and all coefficients below degree b are free. -/
noncomputable section
open Finset MvPolynomial
namespace XXZ.Step61.Auxiliary
open Step37.WeightedMap

abbrev Idx (p b : ℕ) := Fin p ⊕ Fin b
variable {p b : ℕ}
local notation "M" => MvPolynomial (Idx p b) ℂ

def wt : Idx p b → ℕ := Sum.elim (fun i => p-i.val) (fun i => b-i.val)
def out (i : Idx p b) := p+b - (finSumFinEquiv i).val

theorem wt_pos (i : Idx p b) : 0 < wt i := by
  cases i <;> exact Nat.sub_pos_of_lt (Fin.isLt _)

theorem out_pos (i : Idx p b) : 0 < out i :=
  Nat.sub_pos_of_lt (finSumFinEquiv i).isLt

private theorem descending (n : ℕ) : ∏ i : Fin n, (n-i.val) = n.factorial := by
  rw [Fin.prod_univ_eq_prod_range (fun i => n-i), Nat.factorial_eq_prod_range_add_one,
    ← prod_range_reflect (fun i => i+1)]
  refine prod_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  omega

theorem rank_general (f : Idx p b → M)
    (hd : ∀ i k, out i < k → weightedHomogeneousComponent wt k (f i) = 0)
    (h0 : ∀ x : Idx p b → ℂ, (∀ i, eval x (weightedHomogeneousComponent wt (out i) (f i)) = 0) →
      x = 0) :
    Module.Finite (ring f) (M) ∧ General f ((p+b).choose p) := by
  have hf := finite wt (fun i => (wt_pos i).ne') out out_pos f hd h0
  have hi : ∏ i : Idx p b, wt i = p.factorial * b.factorial := by
    rw [Fintype.prod_sum_type]
    exact congrArg₂ (· * ·) (descending p) (descending b)
  have ho : ∏ i : Idx p b, out i = (p+b).factorial :=
    (Equiv.prod_comp finSumFinEquiv (fun i : Fin (p+b) => p+b-i.val)).trans
      (descending (p+b))
  have hr := rank_mul_weight wt out wt_pos out_pos f hd h0
  rw [hi,ho,← Nat.add_choose_mul_factorial_mul_factorial p b,mul_assoc,
    show (p+b).choose b = (p+b).choose p from Nat.choose_symm_add.symm] at hr
  have hh := Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos p)
    (Nat.factorial_pos b)) hr
  exact ⟨hf,hh ▸ general f⟩

def P (p b i : ℕ) : MvPolynomial (Idx p b) ℂ :=
  if h : i < p then X (Sum.inl ⟨i,h⟩) else if i = p then 1 else 0

def S (p b : ℕ) (lead : ℂ) (i : ℕ) : MvPolynomial (Idx p b) ℂ :=
  if i = p then 0 else if h : i < b then X (Sum.inr ⟨i,h⟩)
  else if i = b then C lead else 0

def A (p b : ℕ) : MvPolynomial (Idx p b) ℂ :=
  if h : p < b then X (Sum.inr ⟨p,h⟩) else 1

theorem P_scale (i : ℕ) (x : Idx p b → ℂ) (t : ℂ) :
    eval (fun j => t^wt j * x j) (P p b i) = t^(p-i) * eval x (P p b i) := by
  by_cases h : i < p
  · simp [P,h,wt]
  · simp [P,h,Nat.sub_eq_zero_of_le (le_of_not_gt h)]

theorem S_scale (i : ℕ) (x : Idx p b → ℂ) (t lead : ℂ) :
    eval (fun j => t^wt j * x j) (S p b lead i) = t^(b-i) * eval x (S p b lead i) := by
  by_cases hi : i = p
  · simp [S,hi]
  by_cases h : i < b
  · simp [S,h,hi,wt]
  · by_cases h' : i = b
    · subst i; simp [S,hi]
    · simp [S,h,hi,h']

theorem A_scale (x : Idx p b → ℂ) (t : ℂ) :
    eval (fun j => t^wt j * x j) (A p b) = t^(b-p) * eval x (A p b) := by
  by_cases h : p < b
  · simp [A,h,wt]
  · simp [A,h,Nat.sub_eq_zero_of_le (le_of_not_gt h)]

end XXZ.Step61.Auxiliary

