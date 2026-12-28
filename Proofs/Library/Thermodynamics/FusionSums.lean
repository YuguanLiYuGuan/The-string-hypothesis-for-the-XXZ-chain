import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Steps 69, 70. Finite segments of the actual shifted sum, before
turning the product estimate into bounds on the two factors. -/
noncomputable section
namespace XXZ.Step70.Fusion
open Finset

structure Data where
  l : ℤ → ℂ
  r : ℤ → ℂ
  h : ℤ → ℂ

namespace Data
variable (f : Data) {i k j : ℤ}
def Y (i : ℤ) := f.h i / (f.l i * f.r i)
def inside (i j : ℤ) := ∑ b ∈ Ioo i j, f.Y b
def A (i j : ℤ) := f.l i * f.l j * (f.Y i + f.inside i j)
def B (i j : ℤ) := f.r i * f.r j * (f.inside i j + f.Y j)
def C (i j : ℤ) := f.r i * f.l j * f.inside i j
def p (i j : ℤ) := f.A i j * f.B i j / (f.h i * f.h j)
def Z (i j : ℤ) := f.A i j * f.r i / (f.h i * f.l j)
def W (i j : ℤ) := f.B i j * f.l j / (f.h j * f.r i)
def cL (i k j : ℤ) := f.C i k * f.A i j / (f.A k j * f.h i)
def cR (i k j : ℤ) := f.C k j * f.B i j / (f.B i k * f.h j)
def Regular (i : ℤ) : Prop := f.l i ≠ 0 ∧ f.r i ≠ 0 ∧ f.h i ≠ 0

lemma split_inside (hi : i < k) (hj : k < j) :
    f.inside i j = f.inside i k + f.Y k + f.inside k j := by
  have he : Ioo i j = insert k (Ioo i k ∪ Ioo k j) := by
    ext b
    simp only [mem_Ioo,mem_insert,mem_union];omega
  have hd : Disjoint (Ioo i k) (Ioo k j) := by
    simp only [disjoint_left,mem_Ioo];omega
  unfold inside
  rw [he,sum_insert (by simp),sum_union hd]
  ring

lemma clear_y (hk : f.Regular k) : f.l k * f.r k * f.Y k = f.h k :=
  mul_div_cancel₀ _ (mul_ne_zero hk.1 hk.2.1)

/-- Equation (7), including the minors when a subinterval is empty. -/
lemma minors (hi : i < k) (hj : k < j) (hk : f.Regular k) :
    f.h k*f.C i j = f.B i k*f.A k j - f.C i k*f.C k j ∧
    f.l k*f.C i j = f.C i k*f.l j + f.A k j*f.r i ∧
    f.r k*f.C i j = f.B i k*f.l j + f.C k j*f.r i := by
  unfold A B C
  rw [f.split_inside hi hj,←f.clear_y hk]
  exact ⟨by ring,by ring,by ring⟩

lemma product (hi : f.Regular i) (hj : f.Regular j) :
    f.Z i j * f.W i j = f.p i j := by
  have ⟨_,hr,hh⟩ := hi
  have ⟨hl,_,hh'⟩ := hj
  unfold Z W p
  field_simp

/-- Cross multiplication avoids dividing by a potentially small parent factor. -/
lemma balances
    (ri : f.Regular i) (rk : f.Regular k) (rj : f.Regular j)
    (ha : f.A k j ≠ 0) (hb : f.B i k ≠ 0) :
    f.Z i j * (f.W i k-1) = f.cL i k j * f.Z k j ∧
    f.W i j * (f.Z k j-1) = f.cR i k j * f.W i k := by
  obtain ⟨_,ri',hi'⟩ := ri
  obtain ⟨lj,_,hj'⟩ := rj
  obtain ⟨lk,rk',hk⟩ := rk
  have eh : f.l k*f.r k*f.Y k = f.h k := f.clear_y ⟨lk,rk',hk⟩
  constructor
  · unfold Z W cL
    field_simp
    unfold B C
    rw [←eh]
    ring
  · unfold Z W cR
    field_simp
    unfold A C
    rw [←eh]
    ring

end Data
end XXZ.Step70.Fusion
