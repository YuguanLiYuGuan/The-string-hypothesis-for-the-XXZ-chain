import XXZ.PhaseThreePrimitiveRatio
import XXZ.Step37Compound

/-! Step 60, values §1. Expand the determinant of the trace form by
Cauchy–Binet in the full matrix coordinates. A common multiplier of the
maximal minors enters the determinant squared. -/

noncomputable section
open Polynomial Matrix Finset
namespace XXZ.Step61.Fixed.Comparison
open Step33 Step37

variable {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [CommRing R]

def minor (A : κ → Matrix ι ι R) (f g : κ → ι) : R :=
  (Matrix.of fun i j => A j (f i) (g i)).det

abbrev Picks (ι κ : Type*) [Fintype ι] [Fintype κ] :=
  Sector (Fintype.card (ι × ι)) (Fintype.card κ)

def pick (s : Picks ι κ) (i : κ) : ι × ι :=
  (Fintype.equivFin (ι × ι)).symm (cmp_ord s (Fintype.equivFin κ i))

theorem traceGram_expand (A : κ → Matrix ι ι R) :
    traceGram A = ∑ s : Picks ι κ,
      minor A (Prod.fst ∘ pick s) (Prod.snd ∘ pick s) *
      minor A (Prod.snd ∘ pick s) (Prod.fst ∘ pick s) := by
  let Z (a b : ι × ι → ι) := Matrix.of fun i p => A i (a p) (b p)
  have gram : traceGram A = (Z Prod.fst Prod.snd * (Z Prod.snd Prod.fst).transpose).det := by
    apply congrArg Matrix.det
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Z, Fintype.sum_prod_type]
  let e := Fintype.equivFin κ
  let f := Fintype.equivFin (ι × ι)
  let P := fun a b => (Z a b).submatrix e.symm f.symm
  have hp : Z Prod.fst Prod.snd * (Z Prod.snd Prod.fst).transpose =
      (P Prod.fst Prod.snd * (P Prod.snd Prod.fst).transpose).submatrix e e := by
    simp [P, Matrix.transpose_submatrix]
  have hm (a b : ι × ι → ι) (s : Picks ι κ) :
      ((P a b).submatrix id (cmp_ord s)).det = minor A (a ∘ pick s) (b ∘ pick s) := by
    rw [← Matrix.det_submatrix_equiv_self e ((P a b).submatrix id (cmp_ord s)),
      ← Matrix.det_transpose, minor]
    apply congrArg Matrix.det
    apply Matrix.ext
    intro i j
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.of_apply,
      P, Z, id_eq, Equiv.symm_apply_apply, Function.comp_apply, pick, e, f]
  rw [gram, hp, Matrix.det_submatrix_equiv_self, cmp_cauchyBinet]
  simp only [hm]

variable (A : κ → Matrix ι ι ℚ[X]) (B : κ → Matrix ι ι ℤ[X]) {F : ℚ[X]} {m : ℕ}

theorem eval_traceGram
    (hdeg : ∀ f g, (minor A f g).natDegree ≤ m)
    (h : ∀ f g, (minor B f g).map (Int.castRingHom ℚ) = F * lift m (minor A f g))
    {q : ℚ} (hq : q ≠ 0) :
    ((traceGram B).map (Int.castRingHom ℚ)).eval q =
      (F.eval q * q^m)^2 * (traceGram A).eval (q+q⁻¹) := by
  rw [traceGram_expand, traceGram_expand, Polynomial.map_sum, eval_finsetSum, eval_finsetSum,
    Finset.mul_sum]
  apply sum_congr rfl
  intro s _
  simp only [Polynomial.map_mul, h, eval_mul, eval_lift (hdeg _ _) hq]
  ring

theorem trailingCoeff_traceGram
    (hdeg : ∀ f g, (minor A f g).natDegree ≤ m)
    (h : ∀ f g, (minor B f g).map (Int.castRingHom ℚ) = F * lift m (minor A f g)) :
    ((traceGram B).trailingCoeff : ℚ) =
      F.trailingCoeff^2 * (traceGram A).leadingCoeff := by
  let d := (traceGram A).natDegree
  have he : (traceGram B).map (Int.castRingHom ℚ) * X^d =
      (F * X^m)^2 * lift d (traceGram A) := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0 : ℚ)).mono
    intro q hq
    have hn := ne_of_gt (show 0 < q from hq)
    change Polynomial.eval q _ = Polynomial.eval q _
    rw [eval_mul, eval_traceGram A B hdeg h hn, eval_pow, eval_X,
      eval_mul, eval_pow, eval_mul, eval_pow, eval_X, eval_lift le_rfl hn]
    ring
  have ht := congrArg Polynomial.trailingCoeff he
  simp only [pow_two, trailingCoeff_mul, trailingCoeff_X_pow, mul_one,
    trailingCoeff_lift (show (traceGram A).natDegree ≤ d from le_rfl),
    trailingCoeff_map (Int.castRingHom ℚ) (by exact Int.cast_injective),
    Int.coe_castRingHom] at ht
  simpa only [pow_two] using ht

end XXZ.Step61.Fixed.Comparison
