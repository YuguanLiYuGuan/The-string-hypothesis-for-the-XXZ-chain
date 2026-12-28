import XXZ.PhaseThreeFractions
import Mathlib.Order.Interval.Finset.Fin

/-! Step 61 rank, §3. Factor between the recursively constructed
symmetric expression and an alternating determinant at distinct nodes. -/
noncomputable section
open Finset
namespace XXZ.Step61.Fixed.Alternant
variable {a : ℕ}

def pair (x : Fin a → ℝ) (i j : Fin a) : ℝ :=
  if i < j then (x i + x j)/(x i - x j) else 1

def factor (x : Fin a → ℝ) := ∏ i, ∏ j, pair x i j

theorem factor_ne {x : Fin a → ℝ} (hx : Function.Injective x)
    (hh : ∀ i j, x i ≠ -x j) : factor x ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ => ?_
  unfold pair
  split
  · next hij =>
    exact div_ne_zero (fun he => hh _ _ (eq_neg_of_add_eq_zero_left he))
      (sub_ne_zero.mpr (hx.ne hij.ne))
  · exact one_ne_zero

theorem erase_fin {x : Fin (a+1) → ℝ} (hx : Function.Injective x) (i : Fin (a+1)) :
    (univ.image x).erase (x i) = univ.image (x ∘ i.succAbove) := by
  rw [← image_erase hx, Fin.univ_succAbove a i, erase_cons, map_eq_image, image_image]
  rfl

private theorem sign_count (i : Fin (a+1)) :
    ∏ k : Fin a, (if i.succAbove k < i then (-1:ℝ) else 1) = (-1)^i.val := by
  have h : ∏ j : Fin (a+1), (if j < i then (-1:ℝ) else 1) = (-1)^i.val := by
    rw [← Finset.prod_filter,show univ.filter (fun j => j < i) = Iio i by ext; simp,
      prod_const, Fin.card_Iio]
  rw [Fin.prod_univ_succAbove _ i,ite_eq_right (lt_irrefl _),one_mul] at h
  exact h

theorem factor_rec {x : Fin (a+1) → ℝ} (hx : Function.Injective x) (i : Fin (a+1)) :
    (-1:ℝ)^i.val * factor x =
      weight (univ.image x) (x i) * factor (x ∘ i.succAbove) := by
  have he (j : Fin (a+1)) (hj : j ≠ i) :
      (if j < i then (-1:ℝ) else 1) * pair x i j * pair x j i =
        (x i + x j) / (x i - x j) := by
    rcases hj.lt_or_gt with lt|gt
    · simp only [pair,ite_eq_left lt,ite_eq_right lt.not_gt,mul_one,neg_one_mul]
      rw [add_comm (x j),← div_neg,neg_sub]
    · simp [pair,gt,gt.not_gt]
  rw [weight,erase_fin hx,prod_image (hx.comp Fin.succAbove_right_injective).injOn]
  unfold factor
  rw [Fin.prod_univ_succAbove (fun j => ∏ k, pair x j k) i]
  simp_rw [Fin.prod_univ_succAbove (fun k => pair x _ k) i]
  rw [show pair x i i = 1 by simp [pair],one_mul,prod_mul_distrib,
    ← mul_assoc,← mul_assoc,← sign_count i,← prod_mul_distrib,← prod_mul_distrib]
  congr 1
  · exact prod_congr rfl fun j _ => he _ (Fin.succAbove_ne _ _)
  · simp only [pair,Function.comp_apply,Fin.succAbove_lt_succAbove_iff]

end XXZ.Step61.Fixed.Alternant

