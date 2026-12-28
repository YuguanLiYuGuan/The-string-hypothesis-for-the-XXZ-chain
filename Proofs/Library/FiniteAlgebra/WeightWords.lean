import XXZ.PhaseThreeFixed
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-! Step 61 fixed, §3, after (5). Summing over the first bit applies
the two-state transfer matrix. Its characteristic equation gives a
second-order recurrence with nonnegative coefficients. -/

noncomputable section
open Finset Real
namespace XXZ.Step61.Fixed
namespace Weight

def walls {m : ℕ} (x : Fin m → Bool) : ℕ :=
  ∑ i : Fin (m-1), if x ⟨i.val, by omega⟩ = x ⟨i.val+1, by omega⟩ then 0 else 1

def ones {m : ℕ} (x : Fin m → Bool) : ℕ :=
  ∑ i, if x i then 1 else 0

theorem walls_cons {m : ℕ} (a : Bool) (x : Fin (m+1) → Bool) :
    walls (Fin.cons a x) = (if a = x 0 then 0 else 1) + walls x := by
  let y : Fin (m+1+1) → Bool := Fin.cons a x
  change (∑ i : Fin (m+1), if y i.castSucc = y i.succ
    then 0 else 1) = _
  rw [Fin.sum_univ_succ]
  have h (i : Fin m) : i.succ.castSucc = i.castSucc.succ := rfl
  simp only [y, Fin.castSucc_zero, h, Fin.cons_zero, Fin.cons_succ]
  rfl

theorem ones_cons {m : ℕ} (a : Bool) (x : Fin m → Bool) :
    ones (Fin.cons a x) = (if a then 1 else 0) + ones x := by
  unfold ones
  rw [Fin.sum_univ_succ]
  simp

def mass (m : ℕ) (f : Bool → ℝ) : ℝ :=
  ∑ x : Fin (m+1) → Bool, f (x 0) * ((97 / 48 : ℝ)^walls x * (1/4 : ℝ)^ones x)

def step (f : Bool → ℝ) (b : Bool) : ℝ :=
  ∑ a : Bool, f a * ((97 / 48 : ℝ)^(if a=b then 0 else 1 : ℕ) *
    (1/4 : ℝ)^(if a then 1 else 0 : ℕ))

theorem mass_zero (f : Bool → ℝ) : mass 0 f = f false + f true / 4 := by
  unfold mass
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (0+1) => Bool)),Fintype.sum_prod_type]
  simp [Fin.consEquiv_apply, walls, ones]
  ring

theorem mass_succ (m : ℕ) (f : Bool → ℝ) : mass (m+1) f = mass m (step f) := by
  unfold mass
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1+1) => Bool)),
    Fintype.sum_prod_type_right]
  refine sum_congr rfl fun x _ => ?_
  simp only [step, sum_mul, Fin.consEquiv_apply, Fin.cons_zero, walls_cons, ones_cons, pow_add]
  refine sum_congr rfl fun a _ => ?_
  ring

theorem recurrence (m : ℕ) (f : Bool → ℝ) :
    mass (m+2) f = 5/4 * mass (m+1) f +
      (((97 / 48 : ℝ)^2 - 1)/4) * mass m f := by
  have rel (b : Bool) : step (step f) b =
      5/4 * step f b + (((97 / 48 : ℝ)^2 - 1)/4) * f b := by
    cases b <;> norm_num [step, Fintype.sum_bool] <;> ring
  rw [mass_succ,mass_succ,mass_succ]
  unfold mass
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [rel]
  ring

theorem mass_le (m : ℕ) : mass m (fun _ => 1) ≤ (1+1/4)*lam^m := by
  induction m using Nat.twoStepInduction with
  | zero => rw [mass_zero,pow_zero,mul_one]
  | one =>
    rw [mass_succ,mass_zero,pow_one]
    norm_num [step,Fintype.sum_bool,lam]
    linarith [le_sqrt_of_sq_le (show (103 : ℝ)^2 ≤ 10705 by norm_num)]
  | more m h k =>
    rw [recurrence]
    refine (add_le_add (mul_le_mul_of_nonneg_left k (by norm_num))
      (mul_le_mul_of_nonneg_left h (by norm_num))).trans_eq ?_
    have e : lam^2 = 5/4 * lam + (((97 / 48 : ℝ)^2 - 1)/4) := by
      unfold lam
      linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10705) / 9216
    rw [pow_add lam m 2, pow_succ lam m, e]
    ring

theorem words_bound (m : ℕ) (hm : 0 < m) :
    ∑ x : Fin m → Bool, (97/48 : ℝ)^walls x * (1/4 : ℝ)^ones x ≤
      (1+1/4)*lam^(m-1) := by
  obtain _|m := m
  · omega
  simpa [mass] using mass_le m

end Weight
end XXZ.Step61.Fixed
