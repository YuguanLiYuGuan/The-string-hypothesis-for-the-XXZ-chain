import AnnalsGibbs.NormCone

/-! Section 3, the regular hyperbolic case. A change of basis for
the actual matrices, with no additional metric or word assumptions. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.PassNorm
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Paper117B.Periodic
set_option maxHeartbeats 800000
variable {I : Type} [Fintype I] [DecidableEq I] {m n : ℕ} {η v : ℂ}

open Step61.Site.Fusion.Spin.Exchange Line
open scoped MatrixOrder ComplexOrder
variable {b : Bool} {a t x : ℝ}

theorem metric_of_fixes {A C : PairMatrix m m} {w : ℂ}
    (h : fixes m η v w A) (hu : IsUnit C) (he : C * A * Cᴴ = 1) :
    Metric C η v w := by
  have hi := Matrix.nonsing_inv_mul C ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hc : A = C⁻¹ * (C⁻¹)ᴴ := by
    have he' := congrArg (fun X => C⁻¹ * X * (C⁻¹)ᴴ) he
    have hl : Cᴴ * (C⁻¹)ᴴ = 1 := by rw [←conjTranspose_mul,hi,conjTranspose_one]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hi,Matrix.one_mul,Matrix.mul_assoc,hl,
      Matrix.mul_one,Matrix.mul_one] at he'
    exact he'
  refine ⟨hu,?_⟩
  have ha : liftR A = liftR C⁻¹ * (liftR C⁻¹)ᴴ := by rw [← lift_star,liftR_mul,←hc]
  have hl : lifted C η v w = liftR C * scaled m η v w * liftR C⁻¹ := by
    rw [lifted,transport,scaled,mul_smul_comm,smul_mul_assoc]
  rw [hl,conjTranspose_mul,conjTranspose_mul]
  calc
    _ = liftR C * (scaled m η v w * liftR A * (scaled m η v w)ᴴ) * (liftR C)ᴴ := by
      rw [ha];simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h,←lift_star,liftR_mul,liftR_mul,he,liftR_one]

theorem regular_U {M : ℕ} (h : Valid (M+1) b a t) (hx : x ≠ 0) :
    ∃ H : ℝ, ∀ (n : ℕ) (p : Equiv.Perm (Fin n)) (i j c d : Fin (M+2)),
      ‖U M (anisotropy a) (point (M+1) b a x t) p i j c d‖ ≤ H := by
  obtain ⟨C,hC,he⟩ := normalize_posDef (T_pos h)
  exact bound_of_metric h hx (metric_of_fixes (T_fixes h x hx) hC he)

#print axioms regular_U
end XXZ.AnnalsGibbs.Product.PassNorm
end
