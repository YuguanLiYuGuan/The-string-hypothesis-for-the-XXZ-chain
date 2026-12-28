import XXZ.FcBlockRestriction

/-! The four physical symmetry blocks. Only the generic dimension
hypothesis FC2 is supplied by the caller. -/
noncomputable section
open Polynomial
namespace XXZ.Step37
open Step33

/-- The matrix of each symmetry projection is constant in X. -/
private theorem rational_projection (n : ℕ) (b : Bool × Bool) :
    ∃ E : Matrix (Word n) (Word n) ℚ, E.map C = symProj n b := by
  let p := fun (J : Matrix (Word n) (Word n) ℚ) (σ : Bool) =>
    (1/2:ℚ) • (1 + (if σ then (1:ℚ) else -1) • J)
  have hp (J : Matrix (Word n) (Word n) ℚ) (σ : Bool) :
      (p J σ).map C = sym_proj (J.map C) σ := by
    ext i j
    simp only [p, sym_proj, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, smul_eq_mul, map_mul, map_add, apply_ite C, map_neg, map_zero, map_one]
  refine ⟨p (flipMatrix n) b.1 * p (reflectMatrix n) b.2, ?_⟩
  rw [Matrix.map_mul, hp, hp, sym_symProj_eq]

/-- Choose a rational basis of the image. U includes the block in the
full space, and V projects onto its coordinates. This works also for
a zero-dimensional block. -/
theorem symBlockCoordinates (n : ℕ) (b : Bool × Bool) :
    ∃ (m : ℕ) (U : Matrix (Word n) (Fin m) ℚ) (V : Matrix (Fin m) (Word n) ℚ),
      U.map C * V.map C = symProj n b ∧ V.map C * U.map C = (1 : Matrix (Fin m) (Fin m) ℚ[X]) := by
  obtain ⟨E,he⟩ := rational_projection n b
  have hE : E * E = E := by
    apply Matrix.map_injective (Polynomial.C_injective (R := ℚ))
    change (E * E).map C = E.map C
    rw [Matrix.map_mul, he, sym_symProj_mul_self]
  let f := E.toLin'
  let M := LinearMap.range f
  let a := Pi.basisFun ℚ (Word n)
  obtain ⟨m,c⟩ := Submodule.basisOfPid a M
  let U := LinearMap.toMatrix c a M.subtype
  let V := LinearMap.toMatrix a c f.rangeRestrict
  have hM : M.subtype.comp f.rangeRestrict = f := rfl
  have hM' : f.rangeRestrict.comp M.subtype = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨_, x, rfl⟩
    apply Subtype.ext
    change E.toLin' (E.toLin' x) = E.toLin' x
    rw [← Matrix.toLin'_mul_apply, hE]
  have hUV : U * V = E := by
    unfold U V
    rw [← LinearMap.toMatrix_comp, hM]
    unfold f a
    rw [← Matrix.toLin_eq_toLin', LinearMap.toMatrix_toLin]
  have hVU : V * U = 1 := by
    unfold U V
    rw [← LinearMap.toMatrix_comp, hM', LinearMap.toMatrix_id]
  exact ⟨m,U,V,by rw [← Matrix.map_mul,hUV,he],
    by rw [← Matrix.map_mul,hVU,Matrix.map_one C (map_zero C) (map_one C)]⟩

/-- In every actual symmetry sector there is a rational choice of
coordinates and a polynomial basis of the separately saturated order
whose trace determinant, taken in that sector, is symBlockPoly. -/
theorem symBlockPoly_restricted (n : ℕ) (h2 : FullRank n) (b : Bool × Bool) :
    ∃ (m : ℕ) (U : Matrix (Word n) (Fin m) ℚ) (V : Matrix (Fin m) (Word n) ℚ),
      U.map C * V.map C = symProj n b ∧ V.map C * U.map C = (1 : Matrix (Fin m) (Fin m) ℚ[X]) ∧
      ∃ cb : Module.Basis (Fin (symBlockBasis n b).1) ℚ[X]
          (orderOf (restrictedAlgebra (U.map C) (V.map C))),
        traceGram (fun i => (cb i).val) = symBlockPoly n b := by
  obtain ⟨m,U,V,he,h⟩ := symBlockCoordinates n b
  let r := blockRestriction b (U.map C) (V.map C) h2 he h
  refine ⟨m,U,V,he,h,(symBlockBasis n b).2.map r,?_⟩
  simp only [Module.Basis.map_apply]
  exact blockRestriction_traceGram b (U.map C) (V.map C) h2 he h (symBlockBasis n b).2

theorem tracePoly_symmetry_factor_fc2 (n : ℕ) (h2 : FullRank n) :
    ∃ u : ℚ, u ≠ 0 ∧ tracePoly n = C (u ^ 2) * ∏ b : Bool × Bool, symBlockPoly n b :=
  tracePoly_symmetry_factor n h2 (transferCoeff_reflection n)

theorem M_eq_symBlockPoly_fc2 (n : ℕ) (h2 : FullRank n) :
    M n = ∑ b : Bool × Bool, (symBlockPoly n b).natDegree :=
  M_eq_symBlockPoly n h2 (transferCoeff_reflection n)

theorem degree_symBlockPoly_fc2 (n : ℕ) (hn : 2 ≤ n) (h2 : FullRank n) :
    (2*n).choose n * (2*n)^2 ≤ 32 * ∑ b : Bool × Bool, (symBlockPoly n b).natDegree := by
  rw [← M_eq_symBlockPoly_fc2 n h2]
  exact degree_lower_thirty_two_fc2 n hn h2

end XXZ.Step37

namespace XXZ.Arithmetic
open Step37 MeasureTheory
open scoped ENNReal

theorem xxzPoly_symmetry_factor_fc2 (n : ℕ) (h2 : FullRank n) :
    ∃ u : ℚ, u ≠ 0 ∧ (xxzPoly n).map (Int.castRingHom ℚ) =
      C u * ∏ b : Bool × Bool, symBlockPoly n b :=
  xxzPoly_symmetry_factor n h2 (transferCoeff_reflection n)

theorem xxzPoly_symmetry_roots_fc2 (n : ℕ) (h2 : FullRank n) :
    (polyC (xxzPoly n)).roots = (Finset.univ : Finset (Bool × Bool)).val.bind
      fun b => ((symBlockPoly n b).map (algebraMap ℚ ℂ)).roots :=
  xxzPoly_symmetry_roots n h2 (transferCoeff_reflection n)

theorem xxzPoly_symmetry_rootSum_fc2 (n : ℕ) (h2 : FullRank n) :
    rootSum (polyC (xxzPoly n)).roots =
      ∑ b : Bool × Bool, rootSum ((symBlockPoly n b).map (algebraMap ℚ ℂ)).roots :=
  xxzPoly_symmetry_rootSum n h2 (transferCoeff_reflection n)

/-- In the Δ-coordinate the common factor is 1/M. Individual blocks
may have degree zero, so none of them has been divided by its own degree. -/
theorem xxzPoly_symmetry_rootLaw_fc2 (n : ℕ) (hn : 2 ≤ n) (h2 : FullRank n) :
    (rootLaw (xxzPoly n) (paperPoly_pos hn (coeffCommute_all n) h2) : Measure ℂ) =
      (M n : ℝ≥0∞)⁻¹ •
      ∑ b : Bool × Bool, rootSum ((symBlockPoly n b).map (algebraMap ℚ ℂ)).roots := by
  change ((xxzPoly n).natDegree : ℝ≥0∞)⁻¹ • rootSum (polyC (xxzPoly n)).roots = _
  rw [xxzPoly_degree, xxzPoly_symmetry_rootSum_fc2 n h2]

end XXZ.Arithmetic
