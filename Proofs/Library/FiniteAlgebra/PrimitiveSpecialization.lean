import XXZ.PhaseThreePrimitiveNormalized

/-! Integral polynomial identities can be checked on the physical ray.
Here the variable q in the coefficient ring is finally specialized.
In particular this does not require evaluation at q = 0. -/

noncomputable section
open Polynomial Matrix Complex Finset
namespace XXZ.Step61.Fixed.Comparison

variable {n : ℕ} {q : ℂ}

theorem physical_infinite :
    Set.Infinite ((fun η : ℝ => exp (-(η:ℂ))) '' Set.Ioi 0) := by
  apply (Set.Ioi_infinite (0:ℝ)).image
  intro a _ b _ he
  have hx := congrArg norm he
  simpa [norm_exp] using hx

theorem numericC_ext {B D : ℤ[X]}
    (he : ∀ η : ℝ, 0 < η → numericC (exp (-↑η)) B = numericC (exp (-↑η)) D) :
    B = D := by
  apply Polynomial.map_injective (Int.castRingHom ℂ) (by exact Int.cast_injective)
  apply eq_of_infinite_eval_eq
  apply physical_infinite.mono
  rintro _ ⟨η,hη,rfl⟩
  simp only [Set.mem_ofPred_eq,eval_map]
  exact he η hη

theorem specializeC_ext {B D : Sq n ℤ[X]}
    (he : ∀ η : ℝ, 0 < η → specializeC (exp (-↑η)) B = specializeC (exp (-↑η)) D) :
    B = D := by
  apply Matrix.ext
  intro s t
  apply numericC_ext
  exact fun η hη => congrArg (fun M => M s t) (he η hη)

theorem endpoint_specialize (n j : ℕ) (hq : q ≠ 0) (h : ‖q‖ < 1) :
    specializeC q (endpoint n j) = numericC q (denominator n (2*n)) •
      A n q (-(q^(j+1))) := by
  rw [endpoint,A,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he := congrArg (numericC q) (cofactor_mul (n := n) (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [map_mul] at he
  rw [specializeC_smul, normalizedBaxter_map _ _ hq h, map_mul, map_pow, map_neg, map_pow,
    numericC_X, smul_smul, smul_smul, mul_right_comm, he]

theorem globalDen_specialize (n : ℕ) (hq : q ≠ 0) (h : ‖q‖ < 1) :
    specializeC q (endpoint n 0) = numericC q (globalDen n) •
      ((q^n)⁻¹ • A n q (-q)) := by
  rw [endpoint_specialize _ _ hq h, globalDen, map_mul, map_pow, numericC_X, smul_smul,
    mul_comm (q^n), mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hq), mul_one, pow_one]

end XXZ.Step61.Fixed.Comparison
