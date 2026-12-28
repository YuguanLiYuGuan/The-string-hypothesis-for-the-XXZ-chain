import ProofCoordinate
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Differentiating polynomials in exponential coordinates. The more
general form allows polynomial derivatives of the coordinates, so it
also applies to ordinary affine coordinates. -/
noncomputable section
namespace XXZ.Annals55.Coordinate
open MvPolynomial

variable {X σ : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {Z : X → σ → ℂ} {f : X → ℂ} {v : X}

theorem Poly.differentiable (hf : Poly Z f)
    (hZ : ∀ i, Differentiable ℂ (fun x => Z x i)) : Differentiable ℂ f := by
  obtain ⟨p,hp⟩ := hf
  rw [← funext hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact differentiable_const _
  | add p q ih ik =>
    simp only [map_add]
    exact ih.add ik
  | mul_X p i ih =>
    simp only [map_mul,eval_X]
    exact ih.mul (hZ i)

theorem Poly.directional (hf : Poly Z f)
    (hv : ∀ i, ∃ d, Poly Z d ∧
      ∀ x, HasDerivAt (fun t : ℂ => Z (x + t • v) i) (d x) 0) :
    ∃ g, Poly Z g ∧ ∀ x, HasDerivAt (fun t : ℂ => f (x + t • v)) (g x) 0 := by
  obtain ⟨p,hp⟩ := hf
  rw [← funext hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact ⟨_,Poly.const Z 0,fun _ => hasDerivAt_const _ c⟩
  | add p q ih ik =>
    simp only [map_add]
    obtain ⟨g,hg,hdg⟩ := ih
    obtain ⟨k,hk,hdk⟩ := ik
    exact ⟨_,hg.add hk,fun x => (hdg x).add (hdk x)⟩
  | mul_X p i ih =>
    simp only [map_mul,eval_X]
    obtain ⟨g,hg,hdg⟩ := ih
    obtain ⟨k,hk,hdk⟩ := hv i
    have h : Poly Z (fun x => eval (Z x) p) := ⟨p,fun _ => rfl⟩
    refine ⟨_,(hg.mul (Poly.proj Z i)).add (h.mul hk),fun x => ?_⟩
    simpa only [zero_smul,add_zero] using! (hdg x).mul (hdk x)

theorem Poly.fderiv_of_directional (hf : Poly Z f)
    (hZ : ∀ i, Differentiable ℂ (fun x => Z x i))
    (hv : ∀ i, ∃ d, Poly Z d ∧
      ∀ x, HasDerivAt (fun t : ℂ => Z (x + t • v) i) (d x) 0) :
    Poly Z (fun x => fderiv ℂ f x v) := by
  obtain ⟨g,hg,hd⟩ := hf.directional hv
  have he : g = (fun x => fderiv ℂ f x v) := funext fun x =>
    (hd x).unique (((hf.differentiable hZ) x).hasFDerivAt.hasLineDerivAt v)
  exact he ▸ hg

theorem Poly.fderiv_exp (hf : Poly Z f)
    (hZ : ∀ i, Differentiable ℂ (fun x => Z x i)) (a : σ → ℂ)
    (hv : ∀ i x, HasDerivAt (fun t : ℂ => Z (x + t • v) i) (a i * Z x i) 0) :
    Poly Z (fun x => fderiv ℂ f x v) :=
  hf.fderiv_of_directional hZ fun i => ⟨_,(Poly.const Z (a i)).mul (Poly.proj Z i),hv i⟩
#print axioms Poly.differentiable
#print axioms Poly.directional
#print axioms Poly.fderiv_of_directional
#print axioms Poly.fderiv_exp
end XXZ.Annals55.Coordinate
end
