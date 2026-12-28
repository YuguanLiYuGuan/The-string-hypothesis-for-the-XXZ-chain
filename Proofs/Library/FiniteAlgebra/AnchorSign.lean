import XXZ.PhaseThreeAnchorPick

/-! Multiply out the binary sign projectors as an integral combination
of rows with the same column weights. The two possible global signs are
read separately. -/
noncomputable section
open Finset
namespace XXZ.Step61.Fixed.Anchor
open Step33 Step37 Comparison
variable {n : ℕ}
local notation "I" => Word n
local notation "J" => Fin (2*n)

theorem Test.finSum {p : ℕ → Frame n} {w : Word n → ℤ}
    {κ : Type} (s : Finset κ) (v : κ → Word n → ℂ)
    (h : ∀ i ∈ s, Test p w (v i)) : Test p w (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    refine Lift.basic ⟨_,Realized.zero,fun _ => ?_⟩
    simp
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact Lift.add (h _ (mem_insert_self i s)) (ih (fun j hj => h _ (mem_insert_of_mem hj)))

namespace Readings
open scoped Classical
variable (A : Readings n)

def weighted (a b : I) : ℂ :=
  if A.mask a b then (A.unsigned a:ℂ) *
    ∏ j ∈ A.ends a, (A.signedRow a j b + (A.den a j:ℂ)) else 0

theorem weighted_test (a : I) : Test A.p A.base (A.weighted a) := by
  let v (S : Finset J) (b : I) : ℂ :=
    if A.mask a b then (A.unsigned a:ℂ) * ∏ j ∈ S, A.signedRow a j b else 0
  let c (S : Finset J) : ℂ := ∏ j ∈ A.ends a \ S, (A.den a j:ℂ)
  have ht : Test A.p A.base (∑ S ∈ (A.ends a).powerset, c S • v S) :=
    Test.finSum _ (fun S => c S • v S) (fun S hS =>
      Lift.mul (IsIntegral.prod _ (fun i _ => isIntegral_natCast _)) (A.masked (mem_powerset.mp hS)))
  convert ht using 1
  funext b
  rw [Finset.sum_apply,weighted,prod_add]
  by_cases hm : A.mask a b
  · simp only [v,Pi.smul_apply,smul_eq_mul,ite_eq_left hm,mul_sum]
    apply sum_congr rfl
    intro S _
    unfold c
    ring
  simp [v,hm]

def magnitude (a : I) : ℕ := A.unsigned a * ∏ j ∈ A.ends a, (2*A.den a j)

theorem weighted_self (a : I) : A.weighted a a = A.magnitude a := by
  have he : A.mask a a := ⟨rfl,rfl⟩
  rw [weighted,ite_eq_left he,magnitude,Nat.cast_mul,Nat.cast_prod]
  apply congrArg (_ * ·)
  refine prod_congr rfl fun j hj => ?_
  rw [signedRow,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ (A.end_data hj).1,
    Nat.cast_mul,Nat.cast_ofNat,two_mul]

theorem weighted_zero {a b : I} (hn : b ≠ a) (hg : A.bit a = A.bit b) :
    A.weighted a b = 0 := by
  rw [weighted]
  split
  next h =>
    obtain ⟨hm,ho⟩ := h
    have hx : ¬ ∀ j, (-1:ℂ) ∈ A.O a j → A.root a j = A.root b j :=
      fun h => hn (A.separate a b hm.symm ho.symm h hg).symm
    push Not at hx
    obtain ⟨j,hj,hne⟩ := hx
    have hj' : j ∈ A.ends a := mem_filter.mpr ⟨mem_univ _,hj⟩
    have hsq : (A.root a j)^2 = (A.root b j)^2 := by
      rw [A.square a j hj,A.square b j (by rwa [ho]), A.hole_eq hm (congrFun ho j) (A.end_pos hj')]
    have hneg := (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left hne
    have he : A.root b j = -A.root a j := by rw [hneg,neg_neg]
    rw [prod_eq_zero hj',mul_zero]
    rw [signedRow,Pi.smul_apply,smul_eq_mul,he,mul_neg,div_mul_cancel₀ _ (A.end_data hj').1,
      neg_add_cancel]
  rfl

def bound (a : I) : ℕ := (2*4^n) * A.magnitude a

theorem diagonal_test (a : I) :
    Test A.p A.base (fun b => if a=b then (A.bound a:ℂ) else 0) := by
  let d : ℂ := (4:ℂ)^n
  have hd : d ≠ 0 := pow_ne_zero _ (by norm_num)
  have he : A.bit a = d ∨ A.bit a = -d := sq_eq_sq_iff_eq_or_eq_neg.mp (A.bit_sq a)
  have h0 : A.bit a ≠ 0 := he.elim (fun h => h.symm ▸ hd) (fun h => h.symm ▸ neg_ne_zero.mpr hd)
  have hi : IsIntegral ℤ (d/A.bit a) := by
    rcases he with h|h
    · rw [h,div_self hd];exact isIntegral_one
    rw [h,div_neg,div_self hd]; exact IsIntegral.neg isIntegral_one
  have hj : IsIntegral ℤ d := by
    have hu : IsIntegral ℤ (4:ℂ) := by exact_mod_cast (isIntegral_natCast (R := ℤ) (B := ℂ) 4)
    exact hu.pow _
  have hq : Test A.p 0 (d • (1 : I → ℂ) + (d / A.bit a) • A.bit) :=
    .add (.mul hj (Test.one A.p)) (.mul hi (.basic A.globalSign))
  have hp := Test.product hq (A.weighted_test a)
  rw [zero_add] at hp
  convert hp using 1
  funext b
  simp only [Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one]
  by_cases h : a=b
  · subst b
    rw [ite_eq_left rfl,div_mul_cancel₀ _ h0,A.weighted_self,bound]
    dsimp [d]
    push_cast
    ring
  rw [ite_eq_right h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((A.bit_sq b).trans (A.bit_sq a).symm) with hb|hb
  · rw [A.weighted_zero (Ne.symm h) hb.symm,mul_zero]
  rw [hb,mul_neg,div_mul_cancel₀ _ h0,add_neg_cancel,zero_mul]

end Readings
end XXZ.Step61.Fixed.Anchor

