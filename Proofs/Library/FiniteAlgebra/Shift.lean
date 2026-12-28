import XXZ.PhaseThreeShiftSupport

/-! Section 1 of step61_rank.md. When the displacement equals j, the
substitution c² = 1 - x t + t² can contribute only its constant term.
The remaining coefficients come from the gates before substitution. -/

noncomputable section
open Finset Polynomial
namespace XXZ.Step61.Fixed
open Step33 Step37
variable {n : ℕ}

private theorem univ_eval (x : ℝ) (s t : Word n) (k j : ℕ) :
    (eval₂RingHom (algebraMap ℚ ℝ) x) (((transferUniv n s t).coeff k).coeff j) =
    (eval₂RingHom (algebraMap ℚ ℝ) 0) (((transferUniv n s t).coeff k).coeff j) := by
  let φ (y : ℝ) := mapRingHom (mapRingHom (eval₂RingHom (algebraMap ℚ ℝ) y))
  have h (y : ℝ) : (transferUniv n).map (φ y) =
      transfer (R:=ℝ[X][X]) (L:=2*n) (M:=n) 1 (C X) X := by
    unfold transferUniv
    rw [transfer_map]
    simp only [φ, coe_mapRingHom, map_one, map_C, map_X]
  have e := congrArg (fun A : Matrix (Word n) (Word n) ℝ[X][X] =>
    ((A s t).coeff k).coeff j) ((h x).trans (h 0).symm)
  simpa only [φ, Matrix.map_apply, coe_mapRingHom, coeff_map] using e

theorem transferCoeff_support (j : ℕ) (s t : Word n) (h : location t + j < location s) :
    transferCoeff n j s t = 0 := by
  rw [transferCoeff, Matrix.map_apply, transferPoly, Matrix.map_apply, eval_eq_sum_range,
    finsetSum_coeff]
  apply sum_eq_zero
  intro r _
  rw [coeff_contract (by decide : 2 ≠ (0:ℕ)), coeff_mul]
  apply sum_eq_zero
  intro ab hab
  have e := mem_antidiagonal.mp hab
  rw [transferUniv_support s t _ _ (by omega), zero_mul]

theorem opCoeff_support (x : ℝ) (j : ℕ) (s t : Word n) (h : location t + j < location s) :
    opCoeff n x j s t = 0 := by
  rw [opCoeff, Matrix.map_apply, transferCoeff_support j s t h, map_zero]

theorem opCoeff_top (x : ℝ) (j : ℕ) (s t : Word n) (h : location t + j = location s) :
    opCoeff n x j s t = opCoeff n 0 j s t := by
  simp only [opCoeff, Matrix.map_apply, transferCoeff, transferPoly, eval_eq_sum_range,
    finsetSum_coeff, map_sum]
  apply sum_congr rfl
  intro r _
  rw [coeff_contract (by decide : 2 ≠ (0:ℕ)), coeff_mul, map_sum, map_sum]
  apply sum_congr rfl
  intro ab hab
  have e := mem_antidiagonal.mp hab
  by_cases h₀ : ab.2 = 0
  · have hc : (kappa ^ r).coeff ab.2 = 1 := by
      rw [h₀, coeff_zero_eq_eval_zero]
      simp [kappa]
    rw [hc, mul_one, univ_eval]
  · rw [transferUniv_support s t _ _ (by omega), zero_mul, map_zero, map_zero]

end XXZ.Step61.Fixed
