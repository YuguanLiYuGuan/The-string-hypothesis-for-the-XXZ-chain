import XXZ.PhaseFourIntReduce
/-! Determinant of the scaled differential, in the original coefficient indexing. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Integral
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
variable {n : ℕ}

open Det

def scale (n : ℕ) : ℂ := 2^(n+n)*4^(n^2)
theorem scale_ne : scale n ≠ 0 := by exact mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ (by norm_num))

def scaled (z : ℂ) (w : Index n → ℂ) : Matrix (Index n) (Index n) ℂ :=
  Matrix.of fun i j => (2*4^(degOut i))*((4^(degIn j):ℂ)⁻¹*
    WeightedMap.jacobianAt (coordinate z) w i j)

theorem powers (n : ℕ) :
    (∏ i : Index n, (2:ℂ)*4^(degOut i)) * (∏ j : Index n, (4^(degIn j):ℂ)⁻¹) = scale n := by
  rw [←Finset.prod_mul_distrib]
  have hh (i : Index n) :
      2*4^(degOut i)*(4^(degIn i):ℂ)⁻¹ =
      2*(Sum.elim (fun _ : Fin n => (4:ℂ)^n) (fun _ : Fin n => 1) i) := by
    rw [mul_assoc]
    rcases i with i|i
    · have he : degOut (Sum.inl (β:=Fin n) i) = n+ (n-i.val) := by
        simp [degOut]
        omega
      rw [he,pow_add,mul_assoc,degIn, Sum.elim_inl,mul_inv_cancel₀ (pow_ne_zero _ (by norm_num : (4:ℂ) ≠ 0)),mul_one]
      rfl
    have he : degOut (Sum.inr (α:=Fin n) i) = n-i.val := by
      simp [degOut]
      <;> omega
    rw [he,degIn, Sum.elim_inr,mul_inv_cancel₀ (pow_ne_zero _ (by norm_num : (4:ℂ) ≠ 0))]
    rfl
  simp_rw [hh]
  rw [Finset.prod_mul_distrib,Fintype.prod_sum_type]
  simp [scale,sq,pow_mul,pow_add]

theorem det_scaled (z : ℂ) (w : Index n → ℂ) :
    (scaled z w).det = scale n * (J z w).det := by
  rw [det_J,←powers, mul_assoc]
  let M := WeightedMap.jacobianAt (coordinate z) w
  let N := Matrix.of fun i j => ((4^(degIn j):ℂ)⁻¹ * M i j)
  exact (Matrix.det_mul_column _ N).trans (congrArg (_ * ·) (Matrix.det_mul_row _ M))

def dir (j : Index n) := (4^(degIn j):ℂ)⁻¹ • (Pi.single j (1:ℂ) : Index n → ℂ)

theorem coeff_scaled (z : ℂ) (w : Index n → ℂ) (i j : Index n) :
    scaled z w i j = 4^(degOut i)*mapCoeff n z (w + dir j) i -
      4^(degOut i)*mapCoeff n z (w-dir j) i := by
  have he := centered_map z w (dir j) i
  rw [fderiv_mapCoeff] at he
  conv_lhs at he => rw [dir, Matrix.mulVec_smul,Matrix.mulVec_single_one,Pi.smul_apply,smul_eq_mul]
  simp only [Matrix.col_apply] at he
  rw [scaled,Matrix.of_apply,he]
  ring

end XXZ.Step65.Integral
end
