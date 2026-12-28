import AnnalsGibbs.NormMetric
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! A continuous change of basis. Use the inverse of the positive
square root, via Mathlib's continuous functional calculus. -/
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
variable {X : Type} [TopologicalSpace X] {A : X → Mat I}
  {b : Bool} {α u y : X → ℝ}

theorem inv_cont (hc : Continuous A) (hu : ∀ z, IsUnit (A z)) :
    Continuous (fun z => (A z)⁻¹) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  refine ContinuousAt.comp (f:=A) (g:=Inv.inv) ?_ hc.continuousAt
  apply continuousAt_matrix_inv
  rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
  exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp (hu z)).ne_zero

theorem continuous_basis (hc : Continuous A) (hp : ∀ z, (A z).PosDef) :
    ∃ C : X → Mat I, Continuous C ∧ ∀ z, IsUnit (C z) ∧ C z * A z * (C z)ᴴ = 1 := by
  let B (z : X) := CFC.sqrt (A z)
  have hb : Continuous B := CFC.continuousOn_sqrt.comp_continuous hc
    (fun z => (hp z).posSemidef.nonneg)
  have hu (z : X) : IsUnit (B z) :=
    (CFC.isUnit_sqrt_iff (A z) (hp z).posSemidef.nonneg).mpr (hp z).isUnit
  refine ⟨fun z => (B z)⁻¹, inv_cont hb hu, fun z => ?_⟩
  have hi := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hu z))
  have he : (B z)ᴴ = B z := (CFC.sqrt_nonneg (A z)).posSemidef.isHermitian.eq
  have he' : B z * ((B z)⁻¹)ᴴ = 1 := by
    simpa only [conjTranspose_mul,he,conjTranspose_one] using congrArg Matrix.conjTranspose hi
  have hh : B z * B z = A z := CFC.sqrt_mul_sqrt_self _ (hp z).posSemidef.nonneg
  refine ⟨Matrix.isUnit_nonsing_inv_iff.mpr (hu z),?_⟩
  calc
    _ = (B z)⁻¹ * (B z * B z) * ((B z)⁻¹)ᴴ := by rw [hh]
    _ = 1 := by rw [←Matrix.mul_assoc,hi,Matrix.one_mul,he']

theorem rad_cont (m : ℕ) (ha : Continuous α) (hy : Continuous y) :
    Continuous (fun z => rad m (α z) (y z)) :=
  matrix_continuous m (by unfold anisotropy;fun_prop) (by unfold anisotropy;fun_prop)

theorem T_cont (ha : Continuous α) (hy : Continuous y)
    (h : ∀ z, Valid m b (α z) (y z)) : Continuous (fun z => T m b (α z) (y z)) := by
  have hs := strip ha (continuous_const (y:=(1:ℝ))) hy h (fun _ => one_ne_zero)
  have hr := rad_cont m ha hy
  have hv := hr.matrix_elem (0,0) (0,0)
  refine (hv.inv₀ (fun z => vacuum_nonzero (valid_unit (h z)))).smul (hr.mul ?_)
  apply continuous_matrix
  intro i j
  by_cases e : i.swap = j
  · have hw (k : Fin (m+1)) : Continuous (fun z => (density m b (α z) k.val : ℂ)⁻¹) :=
      (Complex.continuous_ofReal.comp (hs.weights k.val (by omega))).inv₀
        (fun z => Complex.ofReal_ne_zero.mpr (density_pos (h z) _ (by omega)).ne')
    simp only [flipD,Matrix.of_apply,e,ite_true]
    exact (hw i.1).mul (hw i.2)
  simp only [flipD,Matrix.of_apply,e,ite_false]
  exact continuous_const

#print axioms continuous_basis
#print axioms T_cont
end XXZ.AnnalsGibbs.Product.PassNorm
end
