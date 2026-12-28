import ProofPolynomialVec
import ProofPolynomialEqs

/-! Use the coordinates of the cleared equations for the full vector table. -/

set_option autoImplicit false
noncomputable section
namespace XXZ.Annals55.Coordinate
open XXZ.AnnalsGibbs.Q.Generic XXZ.AnnalsGibbs.Q.Generic.ABA

variable {X σ : Type} {Z : X → σ → ℂ} {L M : ℕ}

theorem Inputs.full_mode {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {F : Chain Y L} {s : Sector L M} {p : X → Params Y s} (h : Inputs Z F s p) :
    Mode Z (fun x => F.η (p x).1) := by
  simpa only [add_halves] using h.half.add h.half

theorem periodic_vector_test (l : List (Fin L)) (q : X → Parameters L)
    (z : ∀ s : Sector L M, X → s.val → ℂ)
    (inputs : ∀ s, Inputs Z (family l) s (fun x => (q x, z s x))) :
    ∃ P : MvPolynomial σ ℂ, ∀ x,
      MvPolynomial.eval (Z x) P = (Matrix.of fun t s : Sector L M =>
        vector s ((family l).B s (q x, z s x)) t).det ∧
      (MvPolynomial.eval (Z x) P ≠ 0 ↔
        LinearIndependent ℂ (fun s => vector s ((family l).B s (q x, z s x)))) := by
  refine vector_nonvanishing (C := fun s x => (family l).B s (q x, z s x)) ?_
  intro s i
  have h := inputs s
  exact chain_creation_poly (family l) s (fun x => (q x, z s x)) h.full_mode h.site
    (fun j => (h.shift j).sub h.half) (fun _ => Poly.const Z 1) (fun _ => Poly.const Z 1) i

theorem open_vector_test (l : List (Fin L)) (q : X → Open.Parameters L)
    (z : ∀ s : Sector L M, X → s.val → ℂ)
    (inputs : ∀ s, Inputs Z (Open.family l) s (fun x => (q x, z s x)))
    (hk : Poly Z (fun x => (q x).2.2.2)) :
    ∃ P : MvPolynomial σ ℂ, ∀ x,
      MvPolynomial.eval (Z x) P = (Matrix.of fun t s : Sector L M =>
        vector s ((Open.family l).B s (q x, z s x)) t).det ∧
      (MvPolynomial.eval (Z x) P ≠ 0 ↔
        LinearIndependent ℂ (fun s => vector s ((Open.family l).B s (q x, z s x)))) := by
  refine vector_nonvanishing (C := fun s x => (Open.family l).B s (q x, z s x)) ?_
  intro s i
  have h := inputs s
  have hu (j : s.val) : Mode Z (fun x => (Open.family l).argument s (q x, z s x) j) :=
    (h.shift j).sub h.half
  exact chain_creation_poly (Open.family l) s (fun x => (q x, z s x)) h.full_mode h.site hu
    (fun j => (hu j).cosh.add (hk.mul (hu j).sinh))
    (fun j => (hu j).neg.cosh.add (hk.mul (hu j).neg.sinh)) i

#print axioms periodic_vector_test
#print axioms open_vector_test
end XXZ.Annals55.Coordinate
end
