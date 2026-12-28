import AnnalsGibbs.NormInvariant
import AnnalsGibbs.NormRaiseCommuting

/-! Normalize at the highest weight vector. The commutant test on the
mirror line now identifies the metric with its conjugate transpose. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.PassNorm
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Paper117B.Periodic
set_option maxHeartbeats 800000
variable {I : Type} [Fintype I] [DecidableEq I] {m n : ℕ} {η v : ℂ}

open Step61.Site.Fusion.Spin.Exchange Line
variable {T : PairMatrix m m} {b : Bool} {a x t : ℝ} {w : ℂ}

theorem commute_three {A X Y Z : Mat I}
    (hx : A*X*Aᴴ = X) (hy : A*Y*Aᴴ = Y) (hz : Z*X = 1) : (Y*Z)*A = A*(Y*Z) := by
  have he : (Z*A*X)*Aᴴ = 1 := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc A X Aᴴ,hx,hz]
  have ht : Aᴴ * Z * A = Z := by
    have ht' : Aᴴ * Z * A * X = 1 := by
      simpa only [Matrix.mul_assoc] using mul_eq_one_comm.mp he
    rw [← Matrix.mul_one (Aᴴ * Z * A), ← mul_eq_one_comm.mp hz,←Matrix.mul_assoc,ht',
      Matrix.one_mul]
  calc
    _ = (A*Y*Aᴴ)*Z*A := by rw [hy]
    _ = A*Y*(Aᴴ*Z*A) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [ht,Matrix.mul_assoc]

theorem fixes.commute (h : fixes m η v w T) (ht : IsUnit T) (hv : scalar m η v ≠ 0) :
    liftR (Tᴴ * T⁻¹ - 1) * V m η v w = V m η v w * liftR (Tᴴ * T⁻¹ - 1) := by
  have he : liftR T⁻¹ * liftR T = 1 := by
    rw [liftR_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp ht),liftR_one]
  have hc := commute_three h h.star he
  rw [scaled,mul_smul_comm,smul_mul_assoc] at hc
  have hc' := (smul_right_injective _ (inv_ne_zero hv)) hc
  have hs : liftR (Tᴴ * T⁻¹ - 1) = liftR Tᴴ * liftR T⁻¹ - 1 := by
    rw [liftR_mul,← liftR_one m m]
    ext i j
    by_cases e : i.1 = j.1 <;> simp [liftR,e]
  rw [hs,sub_mul,mul_sub,Matrix.one_mul,Matrix.mul_one,hc']

theorem unique_hermitian (h : Valid m b a t) (ht : IsUnit T)
    (h₁ : T *ᵥ Exchange.basis m 0 0 = Exchange.basis m 0 0)
    (h₂ : Tᴴ *ᵥ Exchange.basis m 0 0 = Exchange.basis m 0 0)
    (hs : ∀ x : ℝ, x ≠ 0 → fixes m (anisotropy a) (point m b a x t) (point m b a x (-t)) T) :
    T.IsHermitian := by
  have hi := Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det _).mp ht)
  have hv := congrArg (T⁻¹ *ᵥ ·) h₁
  rw [mulVec_mulVec,hi,one_mulVec] at hv
  have he : Tᴴ * T⁻¹ - 1 = 0 := by
    apply commuting_line_zero h
    · rw [sub_mulVec,one_mulVec,←mulVec_mulVec,←hv,h₂,sub_self]
    intro x hx
    apply (hs x hx).commute ht
    have hn : (point m b a x t).re ≠ 0 := by rw [point_re]; exact div_ne_zero hx two_ne_zero
    have ha : (anisotropy a).re = 0 := by simp [anisotropy]
    exact mul_ne_zero (sinh_off (by simp [ha,hn])) (sinh_off hn)
  have he' := congrArg (· * T) (sub_eq_zero.mp he)
  rw [Matrix.mul_assoc,hi,Matrix.mul_one,Matrix.one_mul] at he'
  exact he'

#print axioms unique_hermitian
end XXZ.AnnalsGibbs.Product.PassNorm
end
