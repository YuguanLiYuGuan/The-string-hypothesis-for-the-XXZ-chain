import ProofPolynomialJacMatrix

/-! One common tuple of variables can contain the roots of many
solutions. Lift the root directions of a single system by a section
of the projection to its variables. -/
noncomputable section
namespace XXZ.Annals55.Coordinate
open MvPolynomial

variable {X Y σ I : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {Z : X → σ → ℂ} {F : Y → I → ℂ} {V : (I → ℂ) →L[ℂ] Y}

theorem Poly.jacobian_linear (π : X →ₗ[ℂ] Y) (S : Y →ₗ[ℂ] X)
    (hπ : ∀ y, π (S y) = y) (hF : ∀ i, Poly Z (fun x => F (π x) i))
    (hd : Differentiable ℂ F)
    (hv : ∀ j i, ∃ d, Poly Z d ∧ ∀ x, HasDerivAt
      (fun t : ℂ => Z (x + t • S (V (Pi.single j 1))) i) (d x) 0) :
    Poly Z (fun x => (jacobian F V (π x)).det) := by
  apply Poly.det
  intro i j
  obtain ⟨d,hp,hdp⟩ := (hF i).directional (hv j)
  have he : d = (fun x => jacobian F V (π x) i j) := by
    funext x
    rw [jacobian_apply hd]
    have hu : HasDerivAt (fun t : ℂ => F (π x + t • V (Pi.single j 1)) i) (d x) 0 := by
      simpa only [map_add,map_smul,hπ] using hdp x
    exact hu.unique (((differentiableAt_pi.mp (hd (π x))) i).hasFDerivAt.hasLineDerivAt _)
  exact he ▸ hp

theorem Poly.jacobian_projection (π : X →L[ℂ] Y) (S : Y →L[ℂ] X)
    (hπ : ∀ y, π (S y) = y) (hF : ∀ i, Poly Z (fun x => F (π x) i))
    (hZ : ∀ i, Differentiable ℂ (fun x => Z x i))
    (hv : ∀ j i, ∃ d, Poly Z d ∧ ∀ x, HasDerivAt
      (fun t : ℂ => Z (x + t • S (V (Pi.single j 1))) i) (d x) 0) :
    Poly Z (fun x => (jacobian F V (π x)).det) := by
  have hp : Differentiable ℂ (fun x => F (π x)) :=
    differentiable_pi.mpr fun i => (hF i).differentiable hZ
  have hd : Differentiable ℂ F := by
    simpa only [Function.comp_def,hπ] using hp.comp S.differentiable
  exact Poly.jacobian_linear π.toLinearMap S.toLinearMap hπ hF hd hv

theorem jacobian_projection_polynomial (π : X →L[ℂ] Y) (S : Y →L[ℂ] X)
    (hπ : ∀ y, π (S y) = y) (hF : ∀ i, Poly Z (fun x => F (π x) i))
    (hZ : ∀ i, Differentiable ℂ (fun x => Z x i))
    (hv : ∀ j i, ∃ d, Poly Z d ∧ ∀ x, HasDerivAt
      (fun t : ℂ => Z (x + t • S (V (Pi.single j 1))) i) (d x) 0) :
    ∃ p : MvPolynomial σ ℂ, ∀ x,
      eval (Z x) p ≠ 0 ↔ ((fderiv ℂ F (π x)).comp V).IsInvertible := by
  obtain ⟨p,hp⟩ := Poly.jacobian_projection π S hπ hF hZ hv
  exact ⟨p,fun x => by rw [hp,jacobian_ne_iff]⟩
#print axioms Poly.jacobian_linear
#print axioms Poly.jacobian_projection
#print axioms jacobian_projection_polynomial
end XXZ.Annals55.Coordinate
end
