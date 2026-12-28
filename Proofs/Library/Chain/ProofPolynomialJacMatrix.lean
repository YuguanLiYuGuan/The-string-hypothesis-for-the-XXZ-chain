import ProofPolynomialJac
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-! Polynomial determinant of the Jacobian in the root directions.
For parameters and roots in a product, take V to be the second inclusion. -/
noncomputable section
namespace XXZ.Annals55.Coordinate
open MvPolynomial

variable {X σ I : Type} [Fintype I] [DecidableEq I] {Z : X → σ → ℂ}

theorem Poly.det {A : X → Matrix I I ℂ}
    (h : ∀ i j, Poly Z (fun x => A x i j)) :
    Poly Z (fun x => (A x).det) := by
  choose p hp using h
  refine ⟨(Matrix.of p).det, fun x => ?_⟩
  rw [RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => hp i j x)

variable [NormedAddCommGroup X] [NormedSpace ℂ X]
  {F : X → I → ℂ} {V : (I → ℂ) →L[ℂ] X}

def jacobian (F : X → I → ℂ) (V : (I → ℂ) →L[ℂ] X) (x : X) : Matrix I I ℂ :=
  LinearMap.toMatrix' ((fderiv ℂ F x).comp V).toLinearMap

theorem jacobian_apply (hF : Differentiable ℂ F) (V : (I → ℂ) →L[ℂ] X)
    (x : X) (i j : I) :
    jacobian F V x i j = fderiv ℂ (fun y => F y i) x (V (Pi.single j 1)) := by
  rw [fderiv_apply (hF x) i]
  rfl

theorem jacobian_ne_iff (F : X → I → ℂ) (V : (I → ℂ) →L[ℂ] X) (x : X) :
    (jacobian F V x).det ≠ 0 ↔ ((fderiv ℂ F x).comp V).IsInvertible := by
  let T := (fderiv ℂ F x).comp V
  change (LinearMap.toMatrix' T.toLinearMap).det ≠ 0 ↔ T.IsInvertible
  rw [LinearMap.det_toMatrix',ne_eq,LinearMap.det_eq_zero_iff_ker_ne_bot,
    not_ne_iff,LinearMap.ker_eq_bot]
  constructor
  · intro h
    have hbij : Function.Bijective T.toLinearMap :=
      ⟨h,LinearMap.injective_iff_surjective.mp h⟩
    exact ⟨(LinearEquiv.ofBijective T.toLinearMap hbij).toContinuousLinearEquiv,rfl⟩
  · exact fun h => h.bijective.injective

theorem Poly.jacobian_det (hF : ∀ i, Poly Z (fun x => F x i))
    (hZ : ∀ i, Differentiable ℂ (fun x => Z x i))
    (hv : ∀ j i, ∃ d, Poly Z d ∧ ∀ x, HasDerivAt
      (fun t : ℂ => Z (x + t • V (Pi.single j 1)) i) (d x) 0) :
    Poly Z (fun x => (jacobian F V x).det) := by
  have h : Differentiable ℂ F := differentiable_pi.mpr fun i => (hF i).differentiable hZ
  apply Poly.det
  intro i j
  simp only [jacobian_apply h]
  exact (hF i).fderiv_of_directional hZ (hv j)

theorem Poly.jacobian_exp (hF : ∀ i, Poly Z (fun x => F x i))
    (hZ : ∀ i, Differentiable ℂ (fun x => Z x i)) (a : I → σ → ℂ)
    (hv : ∀ j i x, HasDerivAt (fun t : ℂ => Z (x + t • V (Pi.single j 1)) i)
      (a j i * Z x i) 0) :
    Poly Z (fun x => (jacobian F V x).det) :=
  Poly.jacobian_det hF hZ fun j i =>
    ⟨_,(Poly.const Z (a j i)).mul (Poly.proj Z i),hv j i⟩

theorem jacobian_polynomial (hF : ∀ i, Poly Z (fun x => F x i))
    (hZ : ∀ i, Differentiable ℂ (fun x => Z x i))
    (hv : ∀ j i, ∃ d, Poly Z d ∧ ∀ x, HasDerivAt
      (fun t : ℂ => Z (x + t • V (Pi.single j 1)) i) (d x) 0) :
    ∃ p : MvPolynomial σ ℂ, ∀ x,
      eval (Z x) p ≠ 0 ↔ ((fderiv ℂ F x).comp V).IsInvertible := by
  obtain ⟨p,hp⟩ := Poly.jacobian_det hF hZ hv
  exact ⟨p,fun x => by rw [hp,jacobian_ne_iff]⟩
#print axioms Poly.det
#print axioms jacobian_apply
#print axioms jacobian_ne_iff
#print axioms Poly.jacobian_det
#print axioms Poly.jacobian_exp
#print axioms jacobian_polynomial
end XXZ.Annals55.Coordinate
end
