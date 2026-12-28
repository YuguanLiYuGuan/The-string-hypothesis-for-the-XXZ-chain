import XXZ.Paper93BCTLimit
import XXZ.Paper93BCentreCoordinates
import XXZ.PhaseThreeRadiusLayer

/-!
# From the auxiliary coefficient fibres to the data in Lemma 5.4

The line enumeration is an input from the realization theorem. The
lists of roots are constructed from the polynomials, keeping all
multiplicities. No discriminant condition is used in this construction.
-/

noncomputable section
open Finset Polynomial Lagrange
open XXZ.Step61.Auxiliary (first second ordinary centerPolynomial badCenter)
open XXZ.Step61.Limit (segment)
open XXZ.Step61.Dimension (low)
open XXZ.Paper93B.Centre (auxiliaryFibre auxiliary_first auxiliary_second
  auxiliary_centre fibre_equation centre)
namespace XXZ.Paper93B.CT

variable {k n : ℕ} {Q : ℂ[X]} {Γ Ω : Type} {f P : Ω → ℂ[X]}

/-- Enumeration of every root, counting repeated roots. -/
def rootList (h : Q.IsMonicOfDegree k) : Fin k → ℂ :=
  (XXZ.Arithmetic.Exterior.enumerate_roots h.natDegree_eq).choose

theorem nodal_rootList (h : Q.IsMonicOfDegree k) : Q = nodal univ (rootList h) := by
  have he : univ.val.map (rootList h) = Q.roots :=
    (XXZ.Arithmetic.Exterior.enumerate_roots h.natDegree_eq).choose_spec
  refine ((IsAlgClosed.splits Q).eq_prod_roots_of_monic h.monic).trans ?_
  rw [← he]
  simp only [nodal_eq,Finset.prod_eq_multiset_prod,Multiset.map_map,Function.comp_def]

/-- The centre fibre is indexed by the actual solutions in Step 61.
    `index` then identifies the disjoint union with the sampled lines. -/
structure AuxiliaryGroups (n : ℕ) (Γ Ω : Type) (f P : Ω → ℂ[X]) where
  k : Γ → ℕ
  bound : ∀ g, k g ≤ n
  output : Γ → ℂ[X]
  monic : ∀ g, (output g).IsMonicOfDegree (2*k g)
  fibre : ∀ g, Fin ((k g).centralBinom) ≃ auxiliaryFibre (k g) (output g)
  index : (Σ g, Fin ((k g).centralBinom)) ≃ Ω
  target : ∀ g w, f (index ⟨g,w⟩) = output g
  solution : ∀ g w, P (index ⟨g,w⟩) = first (fibre g w).val

namespace AuxiliaryGroups
variable (a : AuxiliaryGroups n Γ Ω f P)

def data : Groups n Γ Ω f P where
  k := a.k
  bound := a.bound
  l g := rootList (a.monic g)
  b g w := rootList (auxiliary_first (a.fibre g w).val)
  index := a.index
  nodes g w := (a.target g w).trans (nodal_rootList _)
  roots g w := (a.solution g w).trans (nodal_rootList _)

/-- The two lists produced by `data` satisfy the actual centre equation. -/
theorem equation (g : Γ) (w : Fin (a.k g).centralBinom) :
    centre (nodal univ (a.data.b g w)) (second ordinary (a.fibre g w).val) =
      nodal univ (a.data.l g) := by
  change centre (nodal univ (rootList (auxiliary_first (a.fibre g w).val))) _ =
    nodal univ (rootList (a.monic g))
  rw [← nodal_rootList,← nodal_rootList,← auxiliary_centre]
  exact fibre_equation (a.monic g) (a.fibre g w)

/-- Every polynomial preimage is represented exactly once. This
    refers to polynomial pairs, not to the individual roots in them. -/
def polynomialPairs (g : Γ) :
    Fin (a.k g).centralBinom ≃ Centre.polynomialFibre (a.k g) (a.output g) :=
  (a.fibre g).trans (Centre.fibreEquiv (a.monic g))

end AuxiliaryGroups

/-- Optional source of an indexing equivalence on the principal open
    from Step 61. The general construction `AuxiliaryGroups.data`
    does not require membership in that open. -/
theorem generic_fibre (hf : Q.IsMonicOfDegree (2*k))
    (hb : MvPolynomial.eval (segment k k 0 (low k Q)) (badCenter k 0) ≠ 0) :
    Nonempty (Fin k.centralBinom ≃ auxiliaryFibre k Q) := by
  obtain ⟨e⟩ := Centre.generic_index hf hb
  exact ⟨e.trans (Centre.fibreEquiv hf).symm⟩

end XXZ.Paper93B.CT
end
