import XXZ.FcGate
import XXZ.BetheSectorCommute

/-! Normalization of the six-vertex weights and commutativity at real parameters.

For positive η and u put t = sinh u / sinh (u + η) and c = sinh η / sinh (u + η).
The addition formula gives c² = 1 - (2 cosh η)t + t². After extending scalars to ℂ,
the transfer matrix evaluated at this point is c^(2L) times the double row
with shifts zero. The same η works for both spectral parameters. -/

noncomputable section

namespace XXZ.Step37

private theorem fc_weight_identity (η u : ℝ) (hη : 0 < η) (hu : 0 < u) :
    (Real.sinh η / Real.sinh (u+η))^2 =
      1 - 2 * Real.cosh η * (Real.sinh u / Real.sinh (u+η)) +
        (Real.sinh u / Real.sinh (u+η))^2 := by
  have h : Real.sinh (u+η) ≠ 0 := (Real.sinh_pos_iff.mpr (add_pos hu hη)).ne'
  field_simp
  rw [Real.sinh_add]
  linear_combination (Real.sinh u)^2 * Real.cosh_sq_sub_sinh_sq η -
    (Real.sinh η)^2 * Real.cosh_sq_sub_sinh_sq u

private theorem fc_sinh_ne_zero {x : ℝ} (hx : 0 < x) : Complex.sinh x ≠ 0 := by
  rw [← Complex.ofReal_sinh, Complex.ofReal_ne_zero]
  exact (Real.sinh_pos_iff.mpr hx).ne'

/-- Both sweeps have 2n vertices, so the overall normalization is c^(2*(2*n)). -/
theorem evaluated_eq_inhomogeneous (n : ℕ) (η u : ℝ) (hη : 0 < η) (hu : 0 < u) :
    ((transferPoly n).map (tr_ev (2 * Real.cosh η)
      (Real.sinh u / Real.sinh (u+η)))).map Complex.ofRealHom =
    (Complex.sinh η / Complex.sinh ((u : ℂ) + η))^(2*(2*n)) •
      Bethe.inhomogeneousSectorTransfer (2*n) n η 0 u := by
  have he := fc_sinh_ne_zero hη
  have hd := fc_sinh_ne_zero (add_pos hu hη)
  rw [Complex.ofReal_add] at hd
  have ha : Complex.sinh η / Complex.sinh ((u : ℂ) + η) *
      (Complex.sinh ((u : ℂ) + η) / Complex.sinh η) = 1 := by field_simp
  have hb : Complex.sinh η / Complex.sinh ((u : ℂ) + η) *
      (Complex.sinh u / Complex.sinh η) = Complex.sinh u / Complex.sinh ((u : ℂ) + η) := by
    field_simp
  rw [tr_transferPoly_ev _ _ _ (fc_weight_identity η u hη hu), transfer_map,
    ← transfer_eq_inhomogeneous, ← transfer_scale, ha, hb, mul_one]
  simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_one, Complex.ofReal_div,
    Complex.ofReal_sinh, Complex.ofReal_add]

/-- The real evaluations commute at any two positive spectral parameters. -/
theorem evaluated_commute (n : ℕ) (η u v : ℝ) (hη : 0 < η) (hu : 0 < u) (hv : 0 < v) :
    Commute ((transferPoly n).map (tr_ev (2 * Real.cosh η) (Real.sinh u / Real.sinh (u+η))))
      ((transferPoly n).map (tr_ev (2 * Real.cosh η) (Real.sinh v / Real.sinh (v+η)))) := by
  change _ * _ = _ * _
  apply Matrix.map_injective Complex.ofRealHom.injective
  dsimp only
  rw [Matrix.map_mul, Matrix.map_mul, evaluated_eq_inhomogeneous n η u hη hu,
    evaluated_eq_inhomogeneous n η v hη hv]
  have h := Bethe.inhomogeneousSectorTransfer_commute (2*n) n η (fc_sinh_ne_zero hη) 0 u v
  exact ((h.smul_left _).smul_right _).eq

end XXZ.Step37
