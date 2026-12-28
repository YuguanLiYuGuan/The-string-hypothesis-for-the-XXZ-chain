import XXZ.FcReflectRow
import XXZ.FcMain

/-! Reflection for the polynomial coefficients in the gate normalization.
We interpolate at the same positive real parameters as for FC1. -/
noncomputable section
open Polynomial
namespace XXZ.Step37
open Step33

theorem transferCoeff_reflect_entry (n j : ℕ) (s t : Word n) :
    transferCoeff n j (reflectWord s) (reflectWord t) = transferCoeff n j s t := by
  apply Polynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
  apply eq_of_infinite_eval_eq
  apply fc_infinite_x.mono
  rintro _ ⟨η,hη,rfl⟩
  let φ := eval₂RingHom (algebraMap ℚ ℝ) (2 * Real.cosh η)
  let A := (transferPoly n).map (Polynomial.map φ)
  have he : A (reflectWord s) (reflectWord t) = A s t := by
    apply eq_of_infinite_eval_eq
    apply (fc_infinite_t hη).mono
    rintro _ ⟨u,hu,rfl⟩
    let p := Real.sinh u / Real.sinh (u+η)
    let B := (transferPoly n).map (tr_ev (2 * Real.cosh η) p)
    have hsh : Complex.sinh (η:ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sinh, Complex.ofReal_ne_zero]
      exact (Real.sinh_pos_iff.mpr hη).ne'
    have q : B.map Complex.ofRealHom (reflectWord s) (reflectWord t) =
        B.map Complex.ofRealHom s t := by
      unfold B p
      rw [evaluated_eq_inhomogeneous n η u hη hu, Matrix.smul_apply, Matrix.smul_apply,
        Bethe.TransferReflection.sector_entry n hsh]
    apply Complex.ofRealHom.injective
    simp only [A, Matrix.map_apply, eval_map, φ]
    exact q
  have hc := congrArg (fun q : ℝ[X] => q.coeff j) he
  simp only [A, Matrix.map_apply, coeff_map, φ, coe_eval₂RingHom] at hc
  simp only [transferCoeff, Matrix.map_apply, eval_map]
  exact hc

/-- Spatial reflection commutes with each coefficient, as a matrix equality over ℚ[X]. -/
theorem transferCoeff_reflection (n j : ℕ) :
    (reflectMatrix n).map C * transferCoeff n j = transferCoeff n j * (reflectMatrix n).map C := by
  apply Matrix.ext
  intro s t
  have h := transferCoeff_reflect_entry n j s (reflectWord t)
  rw [reflectWord_reflectWord] at h
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.map_apply, sym_reflectMatrix_apply, apply_ite C, map_one, map_zero,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (reflectWord s), Finset.sum_eq_single (reflectWord t)]
  · rw [ite_eq_left rfl, ite_eq_left (reflectWord_reflectWord t).symm]
    exact h
  · intro a _ ha
    exact ite_eq_right (fun e => ha ((sym_eq_reflectWord_comm a t).mp e))
  · simp
  · intro a _ ha
    exact ite_eq_right ha
  · simp

end XXZ.Step37
