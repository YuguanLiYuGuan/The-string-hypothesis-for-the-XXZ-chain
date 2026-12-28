import XXZ.PhaseThreeFrozenMarks

/-! Conversion between the ungauged and the monic frozen formulae.
All multiplicities, including a double root at -1, are retained. -/
noncomputable section
open Polynomial Finset Filter Topology
namespace XXZ.FusionPhysicalFrozenShift
open FusionPhysicalFrozenRows FusionPhysicalFrozenGrid FusionPhysicalFrozenAnnulus
variable {I : Type*} [Fintype I] {f : I → ℤ} {b : I → ℂ}

def height (f : I → ℤ) (j : ℕ) : ℕ :=
  ∑ i, ((if (j:ℤ) ≤ f i then 1 else 0) + (if (j:ℤ) < f i then 1 else 0))

theorem order_height (f : I → ℤ) (j : ℕ) :
    order f (j+1) - order f (j-1) = height f j := by
  rw [order, order, ← sum_sub_distrib, height, Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  split_ifs <;> omega

private theorem single {y c : ℂ} (ny : y ≠ 0) (nc : c ≠ 0) (e k : ℤ) :
    y ^ ((if e ≤ k then 1 else 0 : ℕ) + (if e < k then 1 else 0 : ℕ)) *
      factor (e+1) k c y⁻¹ * factor (e+1) k c y =
    (-c)^2 * (if k = e then -c else 1) *
      initial (e-1) k c y * initial (e+1) k c y * ends (e+1) k c y := by
  rcases lt_trichotomy k e with h|rfl|h
  · simp [FusionPhysicalFrozenRows.factor,initial,ends,show k < e+1 by omega,show ¬e-1 < k by omega,
      show ¬e+1 < k by omega,show k ≠ e+1 by omega,h.ne,not_le.mpr h,not_lt.mpr h.le,pow_two]
  · simp [FusionPhysicalFrozenRows.factor,initial,ends,show k ≠ k+1 by omega] <;> field_simp <;> ring
  · rcases eq_or_lt_of_le (by omega : e+1 ≤ k) with rfl|gt
    · simp [FusionPhysicalFrozenRows.factor,initial,ends,atom,show e-1 < e+1 by omega,h,h.le,h.ne'] <;>
        field_simp <;> ring
    · simp [FusionPhysicalFrozenRows.factor,initial,ends,h,h.le,h.ne',gt,gt.ne',not_lt.mpr gt.le,
        show e-1 < k by omega] <;> field_simp <;> ring

theorem shifted (nz : ∀ i, b i ≠ 0) (prod : ∏ i, -b i = 1) (j : ℕ) {y : ℂ} (ny : y ≠ 0) :
    y ^ (height f j) * layer f b ((j:ℤ)+1) y⁻¹ * layer f b ((j:ℤ)+1) y =
    mid f b j * (∏ i, initial ((j:ℤ)-1) (f i) (b i) y) *
      (∏ i, initial ((j:ℤ)+1) (f i) (b i) y) * ∏ i, ends ((j:ℤ)+1) (f i) (b i) y := by
  have h := prod_congr (rfl : (univ:Finset I) = univ)
    (fun i _ => single ny (nz i) j (f i))
  simp only [prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow, prod, one_pow,
    one_mul] at h
  exact h

def leading (n j : ℕ) (f : I → ℤ) (b : I → ℂ) (z : ℂ) :=
  ((-2:ℂ)⁻¹ * z^(2*n) * (if Even j then 1+z else 1)) *
    layer f b ((j:ℤ)+1) z⁻¹ * layer f b ((j:ℤ)+1) z *
      (value (2*n) f b j z - value (2*n) f b j z⁻¹)

theorem leading_eq (nz : ∀ i, b i ≠ 0) (prod : ∏ i, -b i = 1) (j n : ℕ)
    {y : ℂ} (ny : y ≠ 0) :
    y^(height f j) * leading n j f b y =
      mid f b j * y^(2*n) * limitValue (2*n) j f b y := by
  have u : (FusionPhysicalAnnulus.U j).eval y = (if Even j then 1+y else 1) := by
    unfold FusionPhysicalAnnulus.U
    split <;> simp [add_comm]
  unfold leading limitValue
  rw [u]
  linear_combination ((-2:ℂ)⁻¹ * y^(2*n) * (if Even j then 1+y else 1) *
    (value (2*n) f b j y - value (2*n) f b j y⁻¹)) * shifted (f:=f) nz prod j ny
end XXZ.FusionPhysicalFrozenShift

