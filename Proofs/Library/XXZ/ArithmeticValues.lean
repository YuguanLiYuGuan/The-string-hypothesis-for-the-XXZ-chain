import XXZ.ArithmeticSpecial

/-! Arithmetic plan §3 and the review §5. Both finite formulas use
the same degree and leading coefficient in the X-coordinate. -/
noncomputable section
open Polynomial MeasureTheory
namespace XXZ.Arithmetic

def rootAvg (P : ℤ[X]) (f : ℂ → ℝ) :=
  ((polyC P).roots.map (fun z => f (z/2))).sum / P.natDegree

def potential (P : ℤ[X]) (x : ℝ) : ℝ :=
  Real.log ‖(polyC P).eval (2 * (x:ℂ)) / (polyC P).leadingCoeff‖ / P.natDegree

def angleValue (P : ℤ[X]) (s : ℕ) : ℝ :=
  (Real.log ‖((resultant P (angleQ s) P.natDegree (angleQ s).natDegree : ℤ) : ℂ)‖ -
    ((s-1 : ℕ) : ℝ) * Real.log ‖(polyC P).leadingCoeff‖) / P.natDegree

variable {P : ℤ[X]} {s : ℕ}

theorem eval_twice_ne_zero (hp : P ≠ 0) (hr : NoRealRoots P) (x : ℝ) :
    (polyC P).eval (2 * (x:ℂ)) ≠ 0 := by
  intro h
  exact hr _ ((mem_roots (polyC_ne_zero hp)).mpr h) (by simp)

theorem potential_eq (hp : P ≠ 0) (hr : NoRealRoots P) (x : ℝ) :
    potential P x = rootAvg P (fun z => Real.log ‖2 * (x:ℂ) - 2*z‖) := by
  have h := eval_twice_ne_zero hp hr x
  have e := (IsAlgClosed.splits (polyC P)).eval_eq_prod_roots (2 * (x:ℂ))
  rw [e] at h
  have hn := mt Multiset.prod_eq_zero_iff.mpr (right_ne_zero_of_mul h)
  rw [potential, e, mul_div_cancel_left₀ _ (left_ne_zero_of_mul h), log_norm_multiset_prod hn]
  simp only [rootAvg, Multiset.map_map, Function.comp_def,
    mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)]

theorem angleValue_eq (hp : P ≠ 0) (hr : NoRealRoots P) (hs : 0 < s) :
    angleValue P s = rootAvg P (fun z => Real.log (test (angleQ s) z)) := by
  have ha : (polyC P).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (polyC_ne_zero hp)
  have hn : (0 : ℂ) ∉ (polyC P).roots.map (polyC (angleQ s)).eval := by
    intro he
    obtain ⟨z,hz,hz'⟩ := Multiset.mem_map.mp he
    exact hr.angleQ hs z hz hz'
  rw [angleValue, resultant_int_product, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (pow_ne_zero _ ha))
      (norm_ne_zero_iff.mpr (Multiset.prod_ne_zero hn)), norm_pow, Real.log_pow,
    log_norm_multiset_prod hn, angleQ_natDegree hs, add_sub_cancel_left]
  simp only [rootAvg, test, Multiset.map_map, Function.comp_def,
    mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)]

theorem angleValue_eq_sum (hp : P ≠ 0) (hr : NoRealRoots P) (hs : 0 < s) :
    angleValue P s = ∑ k ∈ Finset.Ico 1 s, potential P (Real.cos (k * Real.pi / s)) := by
  have hA : (polyC P).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (polyC_ne_zero hp)
  have hm : (polyC (angleQ s)).Monic := (angleQ_monic hs).map _
  have hn : (0 : ℂ) ∉ (polyC (angleQ s)).roots.map (polyC P).eval := by
    rw [roots_angleQ hs, Multiset.map_map]
    intro he
    obtain ⟨k,_,he⟩ := Multiset.mem_map.mp he
    exact eval_twice_ne_zero hp hr _ he
  rw [angleValue, resultant_comm, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    resultant_int_product, hm.leadingCoeff, one_pow, one_mul,
    log_norm_multiset_prod hn, roots_angleQ hs, Multiset.map_map, Multiset.map_map]
  simp only [potential, norm_div, Real.log_div (norm_ne_zero_iff.mpr (eval_twice_ne_zero hp hr _))
    (norm_ne_zero_iff.mpr hA), ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
  rfl

end XXZ.Arithmetic
