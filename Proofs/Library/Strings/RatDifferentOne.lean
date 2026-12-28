import StringsIX.RatDifferentRelations
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! Extra spin of dimension one. In this dimension L₀(v) has the
single scalar weight s(v). The resulting scalar derivative shifts
the full exponent by a multiple of the identity, with no condition
on the unshifted matrix except nonzero partition function. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
variable {W : Q.Weights} {y : ℂ}

def B₁ (W : Q.Weights) (y r : ℂ) :=
  let v := (-y-W.η)/2
  W.s (v+W.η+r/4) * W.s (v-r/4) /
    (phi W (-y+W.η) * phi W (-y-W.η))

theorem B₁_eq (W : Q.Weights) (y r : ℂ) :
    B₁ W y r = phi W (y-W.η-r/2) * phi W (y+W.η+r/2) /
      (phi W (y-W.η) * phi W (y+W.η)) := by
  simp only [B₁,phi]
  rw [show (-y-W.η)/2+W.η+r/4 = -((y-W.η-r/2)/2) by ring,
    show (-y-W.η)/2-r/4 = -((y+W.η+r/2)/2) by ring,
    show (-y+W.η)/2 = -((y-W.η)/2) by ring,show (-y-W.η)/2 = -((y+W.η)/2) by ring]
  simp only [W.symm.odd_s,neg_mul_neg]

theorem good_one (hy : Good W 1 y) : phi W (y-W.η) ≠ 0 ∧ phi W (y+W.η) ≠ 0 := by
  simp only [Good,phi,Nat.cast_one,one_mul,
    show (-y+W.η)/2 = -((y-W.η)/2) by ring,show (-y-W.η)/2 = -((y+W.η)/2) by ring,
    W.symm.odd_s,neg_ne_zero] at hy
  exact hy

theorem B₁_zero (hy : Good W 1 y) : B₁ W y 0 = 1 := by
  obtain ⟨hm,hp⟩ := good_one hy
  rw [B₁_eq,zero_div,sub_zero,add_zero,div_self (mul_ne_zero hm hp)]

theorem B₁_derivative (hy : Good W 1 y) :
    2 * W.s W.η * deriv (B₁ W y) 0 = site (phi W) W.η (W.s W.η) y := by
  obtain ⟨hm,hp⟩ := good_one hy
  have h₀ := (hasDerivAt_id' (0:ℂ)).div_const 2
  have h₁ := ((phi_analytic W _).differentiableAt.hasDerivAt).comp (0:ℂ)
    (h₀.const_sub (y-W.η))
  have h₂ := ((phi_analytic W _).differentiableAt.hasDerivAt).comp (0:ℂ)
    (h₀.const_add (y+W.η))
  have hd := (h₁.fun_mul h₂).div_const (phi W (y-W.η) * phi W (y+W.η))
  simp only [Function.comp_apply,zero_div,sub_zero,add_zero] at hd
  rw [show B₁ W y = _ from funext (B₁_eq W y),hd.deriv,site]
  simp only [logDeriv_apply]
  field_simp
  ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem scalar_exp (c : ℂ) : NormedSpace.exp (c • (1:Matrix ι ι ℂ)) =
    exp c • (1:Matrix ι ι ℂ) := by
  have hd (x : ℂ) : x • (1:Matrix ι ι ℂ) = Matrix.diagonal (fun _ => x) := by
    ext i j
    by_cases h : i=j <;> simp [Matrix.smul_apply,h]
  rw [hd,hd,Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp,← Complex.exp_eq_exp_ℂ]

theorem finite_ratio (A : Matrix ι ι ℂ) (ha : Matrix.trace (NormedSpace.exp A) ≠ 0)
    (hy : Good W 1 y) (u : ℝ) :
    Matrix.trace (NormedSpace.exp (A + ((u:ℂ)*(2*W.s W.η*deriv (B₁ W y) 0)) •
      (1:Matrix ι ι ℂ))) / Matrix.trace (NormedSpace.exp A) =
      exp (u*site (phi W) W.η (W.s W.η) y) := by
  rw [B₁_derivative hy,Matrix.exp_add_of_commute _ _ ((Commute.one_right A).smul_right _),
    scalar_exp,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul,smul_eq_mul,mul_div_cancel_right₀ _ ha]

abbrev Physical (R : ℕ) := Matrix (Fin R → Bool) (Fin R → Bool) ℂ

theorem limit_ratio (A : ∀ R, Physical R)
    (ha : ∀ᶠ R in atTop, Matrix.trace (NormedSpace.exp (A R)) ≠ 0)
    (hy : Good W 1 y) (u : ℝ)
    (he : Tendsto (fun R => Matrix.trace (NormedSpace.exp (A R +
      ((u:ℂ)*(2*W.s W.η*deriv (B₁ W y) 0)) • (1:Physical R))) /
      Matrix.trace (NormedSpace.exp (A R))) atTop (𝓝 a)) :
    a = exp (u*site (phi W) W.η (W.s W.η) y) := by
  refine tendsto_nhds_unique he (tendsto_const_nhds.congr' ?_)
  filter_upwards [ha] with R hR
  exact (finite_ratio (A R) hR hy u).symm

#print axioms XXZ.AnnalsGibbs.Distinct.limit_ratio
#print axioms XXZ.AnnalsGibbs.Distinct.B₁_eq
#print axioms XXZ.AnnalsGibbs.Distinct.B₁_zero
#print axioms XXZ.AnnalsGibbs.Distinct.B₁_derivative
#print axioms XXZ.AnnalsGibbs.Distinct.scalar_exp
#print axioms XXZ.AnnalsGibbs.Distinct.finite_ratio
end XXZ.AnnalsGibbs.Distinct
end
