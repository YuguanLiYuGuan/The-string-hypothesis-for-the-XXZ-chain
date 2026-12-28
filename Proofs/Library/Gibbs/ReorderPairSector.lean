import AnnalsGibbs.ReorderPair
import AnnalsGibbs.NormQuotDecay
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Section 3, conditioning on one particle-number sector. The comparison
of density matrices and the lower bound on the probability of the sector
are inputs. No simultaneous diagonalization of the two states is used.
Uses mathlib4 v4.36.0, LinearAlgebra/Matrix/PosDef and Trace, Apache 2.0. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder
open Matrix Finset WithLp
open scoped ComplexOrder
set_option maxHeartbeats 850000

variable {I : Type} [Fintype I] {L : ℕ} {p : I → ℝ} {x : I → State L}
    {S A : Product.Physical L} {q C B δ γ : ℝ}

def density (p : I → ℝ) (x : I → State L) : Product.Physical L :=
  ∑ i, (p i : ℂ) • vecMulVec (ofLp (x i)) (star (ofLp (x i)))

theorem vector_trace (A : Product.Physical L) (v : State L) :
    (A * vecMulVec (ofLp v) (star (ofLp v)) * Aᴴ).trace.re = ‖op A v‖^2 := by
  rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, trace_vecMulVec,
    norm_sq_eq_re_inner (𝕜:=ℂ), EuclideanSpace.inner_eq_star_dotProduct]
  rfl

theorem density_trace (p : I → ℝ) (x : I → State L) (A : Product.Physical L) :
    (A * density p x * Aᴴ).trace.re = ∑ i, p i * ‖op A (x i)‖^2 := by
  simp only [density, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, vector_trace]

theorem compare_trace (h : ((C:ℂ) • (S * Sᴴ) - (q:ℂ) • density p x).PosSemidef)
    (A : Product.Physical L) :
    q * (∑ i, p i * ‖op A (x i)‖^2) ≤ C * Product.weighted S A := by
  have ht := (Complex.nonneg_iff.mp ((h.mul_mul_conjTranspose_same A).trace_nonneg)).1
  have hw : (A * (S * Sᴴ) * Aᴴ).trace.re = Product.weighted S A := by
    rw [Product.weighted_trace, trace_mul_cycle, trace_mul_comm (Aᴴ * A)]
  simp only [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hw, density_trace] at ht
  exact sub_nonneg.mp ht

theorem conditional_moment (hC : 0 ≤ C) (hδ : 0 < δ) (hq : 0 < q)
    (hl : δ ≤ q * Real.sqrt L)
    (h : ((C:ℂ) • (S * Sᴴ) - (q:ℂ) • density p x).PosSemidef)
    (ha : Real.sqrt (Product.weighted S A) ≤ B * Real.exp (-γ*L)) :
    ∑ i, p i * ‖op A (x i)‖^2 ≤
      (Real.sqrt (C/δ) * B * (((L:ℝ)+1)*Real.exp (-γ*L)))^2 := by
  have ht : Real.sqrt L ≤ ((L:ℝ)+1)^2 := by
    have hl0 : 0 ≤ (L:ℝ) := Nat.cast_nonneg _
    have hsmall : Real.sqrt L ≤ (L:ℝ)+1 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    exact hsmall.trans (by nlinarith)
  have hc' : C ≤ q * (C / δ) * ((L:ℝ)+1)^2 := by
    have hd := hl.trans (mul_le_mul_of_nonneg_left ht hq.le)
    have hk := mul_le_mul_of_nonneg_left hd (div_nonneg hC hδ.le)
    rwa [div_mul_cancel₀ _ hδ.ne', ← mul_assoc, mul_comm (C/δ) q] at hk
  have hs : Product.weighted S A ≤ (B * Real.exp (-γ*L))^2 := by
    have he := pow_le_pow_left₀ (Real.sqrt_nonneg _) ha 2
    rwa [Real.sq_sqrt (Product.weighted_nonneg _ _)] at he
  apply le_of_mul_le_mul_left _ hq
  refine (compare_trace h A).trans ((mul_le_mul hc' hs (Product.weighted_nonneg _ _)
    (hC.trans hc')).trans_eq ?_)
  simp only [mul_pow, Real.sq_sqrt (div_nonneg hC hδ.le)]
  ring

#print axioms vector_trace
#print axioms density_trace
#print axioms compare_trace
#print axioms conditional_moment
end XXZ.AnnalsGibbs.Inversion.Reorder
end
