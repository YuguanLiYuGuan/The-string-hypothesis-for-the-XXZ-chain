import Mathlib
import XXZ.Step33Real
import Mathlib.Data.Fin.Tuple.Basic

/-! Exact counts of binary words with prescribed numbers of each symbol and
changes. The symbol just before the word fixes the initial run. -/
noncomputable section
open Finset
namespace XXZ.Step33.WallCount

abbrev Bits (N : ℕ) := Fin N → Bool

variable {N : ℕ}

def start (b : Bool) (w : Bits N) : Bits (N+1) :=
  Fin.cons (α := fun _ => Bool) b w

@[simp] lemma start_zero (b : Bool) (w : Bits N) : start b w 0 = b :=
  Fin.cons_zero _ _

@[simp] lemma start_succ (b : Bool) (w : Bits N) (i : Fin N) :
    start b w i.succ = w i := Fin.cons_succ _ _ _

lemma sum_start (b : Bool) (f : Bits (N+1) → ℕ) :
    (∑ w, f w) = (∑ w : Bits N, f (start b w)) + (∑ w : Bits N, f (start (!b) w)) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (N+1) => Bool)) f,
    Fintype.sum_prod_type, Fintype.sum_bool]
  cases b
  · exact add_comm _ _
  · rfl

def num (b : Bool) (w : Bits N) := ∑ i, if w i = b then 1 else 0

def path (b : Bool) (w : Bits N) :=
  ∑ i : Fin N, if start b w i.castSucc = w i then 0 else 1

lemma num_add (b : Bool) (w : Bits N) : num b w + num (!b) w = N := by
  unfold num
  rw [← sum_add_distrib]
  calc
    _ = ∑ _i : Fin N, (1:ℕ) := sum_congr rfl (fun i _ => by cases b <;> cases w i <;> decide)
    _ = _ := by simp

lemma num_start (b c : Bool) (w : Bits N) :
    num b (start c w) = (if c = b then 1 else 0) + num b w := by
  unfold num
  rw [Fin.sum_univ_succ]
  simp

lemma path_start (b c : Bool) (w : Bits N) :
    path b (start c w) = (if b = c then 0 else 1) + path c w := by
  unfold path
  rw [Fin.sum_univ_succ]
  have hz : (0 : Fin (N+1)).castSucc = 0 := rfl
  have hi (i : Fin N) : i.succ.castSucc = i.castSucc.succ := rfl
  simp only [hz, hi, start_zero, start_succ]

/-- Count the remaining symbols after an initial symbol b. The arguments
m and z count subsequent copies of b and of the opposite symbol. -/
def count (N : ℕ) (b : Bool) (m z k : ℕ) : ℕ :=
  ∑ w : Bits N, if num b w = m ∧ num (!b) w = z ∧ path b w = k then 1 else 0

lemma count_step (N : ℕ) (b : Bool) (m z k : ℕ) :
    count (N+1) b m z k =
      (if m = 0 then 0 else count N b (m-1) z k) +
      (if z = 0 ∨ k = 0 then 0 else count N (!b) (z-1) m (k-1)) := by
  unfold count
  rw [sum_start b]
  apply congrArg₂ (· + ·)
  · split
    · apply sum_eq_zero
      intro w _
      cases b <;> simp [num_start, path_start] <;> omega
    · apply sum_congr rfl
      intro w _
      cases b <;> simp [num_start, path_start] <;> split_ifs <;> omega
  · split
    · apply sum_eq_zero
      intro w _
      cases b <;> simp [num_start, path_start] <;> omega
    · apply sum_congr rfl
      intro w _
      cases b <;> simp [num_start, path_start] <;> split_ifs <;> omega

def coef (m : ℕ) : ℕ → ℕ → ℕ
  | z, 0 => if z = 0 then 1 else 0
  | 0, _+1 => 0
  | z+1, k+1 => m.choose ((k+1)/2) * z.choose (k/2)

lemma coef_step (m z k : ℕ) (h : 0 < m + z) :
    coef m z k =
      (if m = 0 then 0 else coef (m-1) z k) +
      (if z = 0 ∨ k = 0 then 0 else coef (z-1) m (k-1)) := by
  cases z with
  | zero =>
    have hm : m ≠ 0 := by omega
    cases k <;> simp [coef,hm]
  | succ z =>
    cases k with
    | zero => simp [coef]
    | succ k =>
      cases k with
      | zero => cases m <;> simp [coef]
      | succ k =>
        cases m with
        | zero =>
          have he : (0:ℕ).choose ((k+1+1)/2) = 0 :=
            Nat.choose_eq_zero_of_lt (by omega)
          simp [coef, he]
        | succ m =>
          simp only [coef, Nat.succ_ne_zero, false_or, ↓reduceIte, Nat.add_sub_cancel]
          rw [show (k+1+1)/2 = k/2 + 1 by omega, Nat.choose_succ_succ']
          ring

lemma count_eq (N : ℕ) (b : Bool) (m z k : ℕ) (h : m+z=N) :
    count N b m z k = coef m z k := by
  induction N generalizing b m z k with
  | zero =>
    have hm : m = 0 := by omega
    have hz : z = 0 := by omega
    subst m z
    cases k <;> simp [count, num, path, coef]
  | succ N ih =>
    rw [count_step, coef_step m z k (by omega)]
    apply congrArg₂ (· + ·)
    · split
      · rfl
      · exact ih _ _ _ _ (by omega)
    · split
      · rfl
      · exact ih _ _ _ _ (by omega)

end XXZ.Step33.WallCount
