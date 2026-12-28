import XXZ.FcDirectionsCurve
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! The terminal block contributes X^k - t^(2k). The initial zero
shifts contribute a power of X, so exactly one lower coefficient varies. -/

noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Step37

variable {N : ℕ} (p : Fin N) {ζ : ℂ}

private theorem direction_prod_split (ζ t : ℂ) :
    (∏ j, (X - C (Complex.sinh (fcDirectionCurve p ζ t j) ^ 2))) =
      X ^ p.val * ∏ j ∈ Finset.range (N - p.val), (X - C ((ζ ^ 2) ^ j * t ^ 2)) := by
  let f (j : ℕ) : ℂ[X] := X - C (Complex.sinh
    (if j < p.val then 0 else fcDirectionShift (ζ ^ (j - p.val) * t)) ^ 2)
  have hf : (∏ j ∈ Finset.range p.val, f j) = X ^ p.val := by
    have he (j : ℕ) (hj : j ∈ Finset.range p.val) : f j = X := by
      simp [f, Finset.mem_range.mp hj]
    rw [Finset.prod_congr rfl he, Finset.prod_const, Finset.card_range]
  have hs (j : ℕ) (_ : j ∈ Finset.range (N - p.val)) :
      f (p.val + j) = X - C ((ζ ^ 2) ^ j * t ^ 2) := by
    have h : ¬ p.val + j < p.val := by omega
    simp only [f, h, ite_false, Nat.add_sub_cancel_left, fcDirectionShift_sinh,
      mul_pow, ← pow_mul, Nat.mul_comm j 2]
  have he := Finset.prod_range_add f p.val (N - p.val)
  rw [Nat.add_sub_of_le p.isLt.le, hf, Finset.prod_congr rfl hs] at he
  change (∏ j : Fin N, f j.val) = _
  rw [Fin.prod_univ_eq_prod_range f, he]

theorem fcDirectionCurve_product (hζ : IsPrimitiveRoot ζ (2 * (N - p.val))) (t : ℂ) :
    (∏ j, (X - C (Complex.sinh (fcDirectionCurve p ζ t j) ^ 2))) =
      X ^ N - C (t ^ (2 * (N - p.val))) * X ^ p.val := by
  have hk : 0 < N - p.val := Nat.sub_pos_of_lt p.isLt
  have h : IsPrimitiveRoot (ζ ^ 2) (N - p.val) := hζ.pow (by omega) rfl
  have ht : (t ^ 2) ^ (N - p.val) = t ^ (2 * (N - p.val)) := (pow_mul _ _ _).symm
  rw [direction_prod_split, ← X_pow_sub_C_eq_prod h hk ht, mul_sub, ← pow_add,
    Nat.add_sub_of_le p.isLt.le, mul_comm (X ^ p.val)]

theorem fcDirectionCurve_cycle_of_primitive (hζ : IsPrimitiveRoot ζ (2 * (N - p.val))) :
    ∀ᶠ t in 𝓝 (0 : ℂ),
      fcDirectionCurve p ζ (ζ*t) = fcShiftCycle p (fcDirectionCurve p ζ t) := by
  have h : IsPrimitiveRoot (ζ ^ (N - p.val)) 2 := hζ.pow (by omega) (Nat.mul_comm _ _)
  exact fcDirectionCurve_cycle p ζ h.eq_neg_one_of_two_right

end XXZ.Step37
