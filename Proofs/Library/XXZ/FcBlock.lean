import XXZ.ArithmeticXXZ
import XXZ.Step37Symmetry

/-!
The four symmetry blocks of the saturated order (review §1.3).
Taking roots is done only after a polynomial identity up to a nonzero
constant. All roots, including common roots of different blocks, are
counted with multiplicity.
-/
noncomputable section
open Finset Polynomial

namespace XXZ.Step37
open Step33 Step34 Step34.Modes Step36

/-- A basis on each block over the PID ℚ[X], including the possible rank-zero block. -/
def symBlockBasis (n : ℕ) (b : Bool × Bool) :
    Σ m : ℕ, Module.Basis (Fin m) ℚ[X] (blockOrder (order n) (symProj n b)) :=
  Submodule.basisOfPid (Matrix.stdBasis ℚ[X] (Word n) (Word n))
    (blockOrder (order n) (symProj n b))

/-- The trace-pairing determinant of the block, using the zero extension
to the half-filled space for the ambient matrix trace. -/
def symBlockPoly (n : ℕ) (b : Bool × Bool) : ℚ[X] :=
  traceGram fun i => (((symBlockBasis n b).2 i : blockOrder (order n) (symProj n b)) :
    Matrix (Word n) (Word n) ℚ[X])

variable (n : ℕ) (h2 : FullRank n)
    (hR : ∀ j, (reflectMatrix n).map C * transferCoeff n j =
      transferCoeff n j * (reflectMatrix n).map C)

include h2 hR

/-- Any four block bases can be used. The scalar square comes from the
change of basis on the full order. -/
theorem tracePoly_symmetry_factor_basis
    {κb : Bool × Bool → Type*} [∀ b, Fintype (κb b)] [∀ b, DecidableEq (κb b)]
    (cb : ∀ b, Module.Basis (κb b) ℚ[X] (blockOrder (order n) (symProj n b))) :
    ∃ u : ℚ, u ≠ 0 ∧ tracePoly n = C (u ^ 2) *
      ∏ b : Bool × Bool, traceGram fun i => ((cb b i :
        blockOrder (order n) (symProj n b)) : Matrix (Word n) (Word n) ℚ[X]) := by
  have hc := coeffCommute_all n
  have he := sym_symProj_mem_order n hc h2 hR
  have ho : ∀ b b', b ≠ b' → symProj n b * symProj n b' = 0 :=
    fun _ _ h => sym_symProj_mul_of_ne n h
  obtain ⟨u, hu, hu'⟩ := grm_traceGram_basis (jointAlgebra n)
    (blk2_basis (jointAlgebra n) (symProj n) he (sym_symProj_mul_self n) ho
      (sym_symProj_sum n) cb) (orderBasis n).2
  rw [blk2_traceGram_basis (jointAlgebra n)
    (fun B hB B' hB' => order_commute n hc hB hB')
    (symProj n) he (sym_symProj_mul_self n) ho (sym_symProj_sum n) cb] at hu'
  exact ⟨u, hu, hu'⟩

theorem tracePoly_symmetry_factor :
    ∃ u : ℚ, u ≠ 0 ∧ tracePoly n = C (u ^ 2) * ∏ b : Bool × Bool, symBlockPoly n b :=
  tracePoly_symmetry_factor_basis n h2 hR (fun b => (symBlockBasis n b).2)

theorem symBlockPoly_ne_zero (b : Bool × Bool) : symBlockPoly n b ≠ 0 := by
  obtain ⟨u, _, he⟩ := tracePoly_symmetry_factor n h2 hR
  have hn := grm_tracePoly_ne_zero n (coeffCommute_all n)
  rw [he] at hn
  exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hn) b (Finset.mem_univ b)

theorem M_eq_symBlockPoly :
    M n = ∑ b : Bool × Bool, (symBlockPoly n b).natDegree :=
  M_eq_symmetry_blocks n (coeffCommute_all n) h2 hR (fun b => (symBlockBasis n b).2)

end XXZ.Step37

namespace XXZ.Arithmetic
open Step37
open MeasureTheory

variable (n : ℕ) (h2 : FullRank n)
    (hR : ∀ j, (reflectMatrix n).map C * transferCoeff n j =
      transferCoeff n j * (reflectMatrix n).map C)

include h2 hR

/-- The primitive integral polynomial and the product of the four
rational block determinants differ by a nonzero rational scalar. -/
theorem xxzPoly_symmetry_factor :
    ∃ u : ℚ, u ≠ 0 ∧ (xxzPoly n).map (Int.castRingHom ℚ) =
      C u * ∏ b : Bool × Bool, symBlockPoly n b := by
  obtain ⟨c,hc,_,_,hp,_⟩ := paperPoly_spec n (coeffCommute_all n)
  obtain ⟨u,hu,he⟩ := tracePoly_symmetry_factor n h2 hR
  refine ⟨c * u^2, mul_ne_zero hc (pow_ne_zero 2 hu), ?_⟩
  rw [xxzPoly, hp, he, C_mul, mul_assoc]

/-- Equality in Multiset ℂ in the X-coordinate, before dividing each
root by 2. No squarefree or disjoint-root hypothesis is required. -/
theorem xxzPoly_symmetry_roots :
    (polyC (xxzPoly n)).roots = (Finset.univ : Finset (Bool × Bool)).val.bind
      fun b => ((symBlockPoly n b).map (algebraMap ℚ ℂ)).roots := by
  obtain ⟨u,hu,he⟩ := xxzPoly_symmetry_factor n h2 hR
  have hinj := (algebraMap ℚ ℂ).injective
  have hc : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
    Subsingleton.elim _ _
  have hm : algebraMap ℚ ℂ u ≠ 0 := (map_ne_zero_iff _ hinj).mpr hu
  rw [polyC, ← hc, ← Polynomial.map_map, he, Polynomial.map_mul,
    Polynomial.map_C, roots_C_mul _ hm, Polynomial.map_prod]
  exact roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun b _ =>
    (Polynomial.map_ne_zero_iff hinj).mpr (symBlockPoly_ne_zero n h2 hR b))

/-- In the Δ-coordinate, the unnormalized joint counting measure is
exactly the sum of the four counting measures. -/
theorem xxzPoly_symmetry_rootSum :
    rootSum (polyC (xxzPoly n)).roots =
      ∑ b : Bool × Bool, rootSum ((symBlockPoly n b).map (algebraMap ℚ ℂ)).roots := by
  rw [xxzPoly_symmetry_roots n h2 hR, rootSum, Multiset.map_bind, Multiset.sum_bind]
  rfl

end XXZ.Arithmetic
