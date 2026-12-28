import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! Finite form of the logarithmic inequality in §4 of the arithmetic notes.
All roots are counted with multiplicity, in the variable X = 2Δ. Nonvanishing
is tested at complex roots. No Bézout identity over the integers is needed. -/

noncomputable section
open Polynomial
namespace XXZ.Arithmetic

/-- Coefficient extension without rescaling the variable. -/
def polyC (P : ℤ[X]) : ℂ[X] := P.map (Int.castRingHom ℂ)

theorem natDegree_polyC (P : ℤ[X]) : (polyC P).natDegree = P.natDegree :=
  natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective) P

theorem polyC_ne_zero {P : ℤ[X]} (h : P ≠ 0) : polyC P ≠ 0 :=
  (Polynomial.map_ne_zero_iff (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective)).mpr h

theorem card_roots_polyC (P : ℤ[X]) : (polyC P).roots.card = P.natDegree :=
  (IsAlgClosed.splits (polyC P)).natDegree_eq_card_roots.symm.trans (natDegree_polyC P)

/-- The resultant in ℤ, evaluated by the complex roots of the first polynomial. -/
theorem resultant_int_product (P Q : ℤ[X]) :
    ((resultant P Q P.natDegree Q.natDegree : ℤ) : ℂ) =
    (polyC P).leadingCoeff ^ Q.natDegree *
      ((polyC P).roots.map (polyC Q).eval).prod := by
  have h := resultant_eq_prod_eval (polyC P) (polyC Q) Q.natDegree
    (natDegree_polyC Q).le (IsAlgClosed.splits _)
  rw [natDegree_polyC P] at h
  exact (resultant_map_map P Q P.natDegree Q.natDegree (Int.castRingHom ℂ)).symm.trans h

theorem log_norm_multiset_prod {s : Multiset ℂ} (h : 0 ∉ s) :
    Real.log ‖s.prod‖ = (s.map fun z => Real.log ‖z‖).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx : x ≠ 0 := fun e => h (e ▸ Multiset.mem_cons_self _ _)
    have hs : 0 ∉ s := fun e => h (Multiset.mem_cons_of_mem e)
    rw [Multiset.prod_cons, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hx)
      (norm_ne_zero_iff.mpr (Multiset.prod_ne_zero hs)), ih hs,
      Multiset.map_cons, Multiset.sum_cons]

/-- The leading coefficient accounts for the full logarithmic loss. -/
theorem log_resultant_lower (P Q : ℤ[X]) (hp : P ≠ 0)
    (h : ∀ z ∈ (polyC P).roots, (polyC Q).eval z ≠ 0) :
    -(Q.natDegree : ℝ) * Real.log ‖(polyC P).leadingCoeff‖ ≤
      ((polyC P).roots.map (fun z => Real.log ‖(polyC Q).eval z‖)).sum := by
  have ha : (polyC P).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (polyC_ne_zero hp)
  have hs : (0 : ℂ) ∉ (polyC P).roots.map (polyC Q).eval := by
    intro he
    obtain ⟨z, hz, hzero⟩ := Multiset.mem_map.mp he
    exact h z hz hzero
  have hr : resultant P Q P.natDegree Q.natDegree ≠ 0 := by
    intro he
    have he' := resultant_int_product P Q
    rw [he, Int.cast_zero] at he'
    exact mul_ne_zero (pow_ne_zero _ ha) (Multiset.prod_ne_zero hs) he'.symm
  have h1 : 1 ≤ ‖((resultant P Q P.natDegree Q.natDegree : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hr
  have h2 := Real.log_nonneg h1
  rw [resultant_int_product, norm_mul, Real.log_mul
    (norm_ne_zero_iff.mpr (pow_ne_zero _ ha))
    (norm_ne_zero_iff.mpr (Multiset.prod_ne_zero hs)),
    norm_pow, Real.log_pow, log_norm_multiset_prod hs, Multiset.map_map] at h2
  rw [neg_mul, neg_le_iff_add_nonneg']
  exact h2

end XXZ.Arithmetic

