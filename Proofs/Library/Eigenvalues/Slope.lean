import Mathlib
import XXZ.Step36Pencil

/-! Step 36, general part 3. Theorem A of `axis_route.md`: for a pencil `A + z B` and a level
`c` that is not an eigenvalue of `B`, the number of real branches of slope `c`, counted with
multiplicity over finitely many real points, is at most the total defect at the other points.

The global step is a count of zeros of two polynomials (`count_of_local`). The two local
estimates are `real_order` and `complex_order`. The remaining inputs are collected in
`SlopeInputs`: the auxiliary polynomial with its behaviour at infinity, and the Puiseux root
families. Both are statements about the pencil alone; they are proved for real symmetric
pencils in `Step36TheoremA.lean`. Nothing here refers to the XXZ chain. -/
noncomputable section
open Polynomial Finset Filter Topology
namespace XXZ.Pencil

/-- Zeros of two polynomials: if `Q` has at least the degree of `P`, the local excess of `P`
over `Q` on a set `S` is paid for by the local excess of `Q` over `P` elsewhere. -/
theorem count_of_local {P Q : ℂ[X]} (hdeg : P.natDegree ≤ Q.natDegree)
    (w : ℂ → ℕ) (hw : ∀ a, Q.rootMultiplicity a ≤ P.rootMultiplicity a + w a)
    (S : Finset ℂ) (κ : ℂ → ℕ)
    (hκ : ∀ t ∈ S, Q.rootMultiplicity t + κ t ≤ P.rootMultiplicity t) :
    ∑ t ∈ S, κ t ≤ ∑ a ∈ Q.roots.toFinset \ S, w a := by
  classical
  let T := Q.roots.toFinset ∪ S
  have hsub : ∀ (R : ℂ[X]) (U : Finset ℂ), R.roots.toFinset ⊆ U →
      ∑ a ∈ U, R.rootMultiplicity a = Multiset.card R.roots := by
    intro R U hU
    rw [← Multiset.toFinset_sum_count_eq R.roots]
    symm
    refine (sum_subset hU fun a _ ha => ?_).trans (sum_congr rfl fun a _ => count_roots R)
    exact Multiset.count_eq_zero_of_notMem (fun h => ha (Multiset.mem_toFinset.mpr h))
  have hQ : ∑ a ∈ T, Q.rootMultiplicity a = Q.natDegree := by
    rw [hsub Q T subset_union_left]
    exact (IsAlgClosed.splits Q).natDegree_eq_card_roots.symm
  have hP : ∑ a ∈ T, P.rootMultiplicity a ≤ P.natDegree := by
    calc ∑ a ∈ T, P.rootMultiplicity a
        ≤ ∑ a ∈ T ∪ P.roots.toFinset, P.rootMultiplicity a :=
          sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => Nat.zero_le _
      _ = Multiset.card P.roots := hsub P _ subset_union_right
      _ ≤ P.natDegree := card_roots' P
  have hST : S ⊆ T := subset_union_right
  have hTS : T \ S = Q.roots.toFinset \ S := union_sdiff_right _ _
  have h1 := sum_sdiff (f := fun a => P.rootMultiplicity a) hST
  have h2 := sum_sdiff (f := fun a => Q.rootMultiplicity a) hST
  have h3 : ∑ a ∈ T \ S, Q.rootMultiplicity a ≤
      ∑ a ∈ T \ S, P.rootMultiplicity a + ∑ a ∈ T \ S, w a := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun a _ => hw a
  have h4 : ∑ t ∈ S, Q.rootMultiplicity t + ∑ t ∈ S, κ t ≤ ∑ t ∈ S, P.rootMultiplicity t := by
    rw [← sum_add_distrib]
    exact sum_le_sum hκ
  rw [← hTS]
  omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Total defect of a matrix: its size minus the number of independent eigenvectors. For a
diagonalizable matrix it is zero. -/
def defect (M : Matrix ι ι ℂ) : ℕ :=
  Fintype.card ι - ∑ e ∈ M.charpoly.roots.toFinset, geom M e

/-- The inputs of the slope count (proved in `Step36TheoremA.lean`).

* `aux`: an auxiliary polynomial `G` (the product of the distinct irreducible factors of the
  characteristic polynomial) whose denominator `Q` is not zero, and for every real level `c`
  that is not an eigenvalue of `B` the numerator `P_c` is not zero and has degree at most
  that of `Q` (the slope function has a finite nonzero limit at infinity);
* `puiseux`: at every point of the parameter plane the eigenvalues are analytic functions of a
  root of the local parameter. -/
structure SlopeInputs (A B : Matrix ι ι ℂ) : Prop where
  aux : ∃ G : ℂ[X][X], Aux A B G ∧ slopeDen (charF A B) G ≠ 0 ∧
    ∀ c : ℝ, ¬ B.charpoly.IsRoot (c:ℂ) →
      slopeNum (charF A B) G c ≠ 0 ∧
        (slopeNum (charF A B) G c).natDegree ≤ (slopeDen (charF A B) G).natDegree
  puiseux : ∀ a : ℂ, ∃ (N : ℕ) (ρ : ι → ℂ → ℂ), ComplexFamily A B a N ρ

/-- The slope count from its inputs. `S` is any finite set of real points, each with an
analytic root family; the left side counts the branches whose slope at the point equals `c`. -/
theorem slope_count {A B : Matrix ι ι ℂ} (hin : SlopeInputs A B) (c : ℝ)
    (hc : ¬ B.charpoly.IsRoot (c:ℂ)) (S : Finset ℝ) (μ : ℝ → ι → ℝ → ℝ)
    (hμ : ∀ t ∈ S, RealFamily A B t (μ t)) :
    ∃ Z : Finset ℂ, (∀ a ∈ Z, ∀ t ∈ S, a ≠ (t:ℂ)) ∧
      ∑ t ∈ S, (univ.filter fun i => deriv (μ t i) t = c).card ≤
        ∑ a ∈ Z, defect (A + a • B) := by
  classical
  obtain ⟨G, hG, hQ, hinf⟩ := hin.aux
  obtain ⟨hP, hdeg⟩ := hinf c hc
  let S' : Finset ℂ := S.image fun t : ℝ => (t:ℂ)
  let κ : ℂ → ℕ := fun a => (univ.filter fun i => deriv (μ a.re i) a.re = c).card
  have hw : ∀ a, (slopeDen (charF A B) G).rootMultiplicity a ≤
      (slopeNum (charF A B) G c).rootMultiplicity a + defect (A + a • B) := by
    intro a
    obtain ⟨N, ρ, hρ⟩ := hin.puiseux a
    have h := complex_order hG (c:ℂ) hρ hP hQ
    unfold defect
    omega
  have hκ : ∀ a ∈ S', (slopeDen (charF A B) G).rootMultiplicity a + κ a ≤
      (slopeNum (charF A B) G c).rootMultiplicity a := by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := mem_image.mp ha
    have h := real_order hG c (hμ t ht) hP
    simpa [κ] using h
  have hcount := count_of_local hdeg (fun a => defect (A + a • B)) hw S' κ hκ
  refine ⟨(slopeDen (charF A B) G).roots.toFinset \ S', ?_, ?_⟩
  · intro a ha t ht hat
    exact (mem_sdiff.mp ha).2 (mem_image.mpr ⟨t, ht, hat.symm⟩)
  · refine le_trans (le_of_eq ?_) hcount
    rw [sum_image fun x _ y _ hxy => Complex.ofReal_injective hxy]
    simp [κ]

end XXZ.Pencil
