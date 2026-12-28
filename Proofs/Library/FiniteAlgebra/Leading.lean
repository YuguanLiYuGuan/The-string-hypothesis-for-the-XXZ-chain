import XXZ.PhaseThreeMain
import XXZ.Step37Compound
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! Step 60, values §1. The determinant of the trace form is the sum of
squares of the exterior coordinates. When these coordinates are integral,
Gauss's lemma compares its leading coefficient with that of the primitive
trace polynomial. -/

noncomputable section
open Polynomial Filter Matrix
namespace XXZ.Step61.Fixed
open Step33 Step37 Arithmetic
variable {n : ℕ}

/-- Integrality of the maximal minors suffices, even when the individual
basis matrices have rational polynomial entries. -/
theorem IntegralCoordinates.orderGram_int {a : OrderBasis n} (h : IntegralCoordinates a) :
    ∃ q : ℤ[X], orderGram a = q.map (Int.castRingHom ℚ) := by
  let Z : Matrix (Word n) (Word n × Word n) ℚ[X] :=
    Matrix.of fun i p => (a i).val p.1 p.2
  have gram : orderGram a = (Z * Z.transpose).det := by
    apply congrArg Matrix.det
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Z, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    have hs := order_transpose n (coeffCommute_all n) (a j).property
    exact congrArg (fun z => (a i).val u v * z) (congrArg (fun A => A u v) hs)
  let e := Fintype.equivFin (Word n)
  let f := Fintype.equivFin (Word n × Word n)
  let P := Z.submatrix e.symm f.symm
  have hp : Z * Z.transpose = (P * P.transpose).submatrix e e := by
    simp [P, Matrix.transpose_submatrix]
  have hm (s : Sector (Fintype.card (Word n × Word n)) (Fintype.card (Word n))) :
      ∃ q : ℤ[X], (P.submatrix id (cmp_ord s)).det = q.map (Int.castRingHom ℚ) := by
    let p := fun i : Word n => f.symm (cmp_ord s (e i))
    obtain ⟨q,hq⟩ := h (fun i => (p i).1) (fun i => (p i).2)
    refine ⟨q, ?_⟩
    rw [← hq, ← Matrix.det_submatrix_equiv_self e (P.submatrix id (cmp_ord s)),
      ← Matrix.det_transpose]
    congr 1
    apply Matrix.ext
    intro i j
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.of_apply,
      P, Z, id_eq, Equiv.symm_apply_apply, p]
  choose q hq using hm
  refine ⟨∑ s, q s * q s, ?_⟩
  rw [gram, hp, Matrix.det_submatrix_equiv_self, cmp_cauchyBinet]
  simp only [hq, Polynomial.map_sum, Polynomial.map_mul]

theorem IntegralCoordinates.leading_le {a : OrderBasis n} (h : IntegralCoordinates a) :
    ((xxzPoly n).leadingCoeff : ℝ) ≤ |((orderGram a).leadingCoeff : ℝ)| := by
  obtain ⟨q,hq⟩ := h.orderGram_int
  obtain ⟨r,hr,he⟩ := orderGram_multiple a
  obtain ⟨_,_,hp,_,_,_⟩ := paperPoly_spec n (coeffCommute_all n)
  have hd : xxzPoly n ∣ q := by
    apply (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hp).mpr
    rw [← hq, he]
    exact dvd_mul_left _ _
  have h0 : q.leadingCoeff ≠ 0 := by
    apply leadingCoeff_ne_zero.mpr
    intro hz
    have hm : (xxzPoly n).map (Int.castRingHom ℚ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (show Function.Injective (Int.castRingHom ℚ)
        from Int.cast_injective)).mpr hp.ne_zero
    apply mul_ne_zero (C_ne_zero.mpr hr) hm
    rw [← he, hq, hz, Polynomial.map_zero]
  have hh : (xxzPoly n).leadingCoeff ≤ |q.leadingCoeff| := by
    by_contra! hn
    exact h0 (Int.eq_zero_of_abs_lt_dvd (leadingCoeff_dvd_leadingCoeff hd) hn)
  rw [hq, leadingCoeff_map_of_injective (show Function.Injective (Int.castRingHom ℚ)
    from Int.cast_injective), Int.coe_castRingHom, Rat.cast_intCast]
  exact_mod_cast hh

theorem OrderLeadingBound.leading (h : OrderLeadingBound) : Arithmetic.LeadingBound := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn
  obtain ⟨a,ha,hlog⟩ := hn
  obtain ⟨_,_,_,hl,_,_⟩ := paperPoly_spec n (coeffCommute_all n)
  have hp : 0 < ((xxzPoly n).leadingCoeff : ℝ) := by exact_mod_cast hl
  exact (Real.log_le_log hp ha.leading_le).trans hlog

end XXZ.Step61.Fixed
