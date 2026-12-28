import TauCeti.Analysis.Matrix.Frobenius
import AnnalsGibbs.GibbsCut
/- The Hilbert--Schmidt identity at thermal/04_inversion.tex:162.
Uses Matrix.frobenius_inner_eq_trace_conjTranspose_mul from the pinned
TauCeti.Analysis.Matrix.Frobenius (Tau Ceti contributors, Apache 2.0). -/
noncomputable section
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder InnerProductSpace
namespace XXZ.AnnalsGibbs.Product

theorem trace_sandwich {n : Type} [Fintype n] [DecidableEq n]
    (S Y : Matrix n n ℂ) (h : 0 ≤ S) :
    (Yᴴ * S * Y * S⁻¹).trace =
      (((CFC.sqrt S) * Y * (CFC.sqrt S)⁻¹)ᴴ * (CFC.sqrt S * Y * (CFC.sqrt S)⁻¹)).trace := by
  let H := CFC.sqrt S
  have h1 : Hᴴ = H := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have h2 : H * H = S := CFC.sqrt_mul_sqrt_self _ h
  have h3 : H⁻¹ * H⁻¹ = S⁻¹ := by rw [← Matrix.mul_inv_rev, h2]
  change _ = ((H * Y * H⁻¹)ᴴ * (H * Y * H⁻¹)).trace
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_nonsing_inv, h1,
    Matrix.mul_assoc H⁻¹, trace_mul_comm H⁻¹]
  simp only [Matrix.mul_assoc, h3]
  rw [← Matrix.mul_assoc H H, h2]

open scoped Matrix.Norms.Frobenius in
theorem HS_sq {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    (Xᴴ * X).trace = ((‖X‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
  simp

#print axioms trace_sandwich
#print axioms HS_sq
end XXZ.AnnalsGibbs.Product
end
