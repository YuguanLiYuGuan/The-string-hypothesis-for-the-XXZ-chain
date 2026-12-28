import XXZ.FcWeightTop
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Reverse

/-! Coefficients of (F) under the weighted substitution. For the coefficient
of s^j, comparing the polynomial in t with its expression at inverse scale
bounds its degree by 2n-j and identifies its coefficient of that degree. -/

noncomputable section
open Polynomial
namespace XXZ.Step37.FcWronskian

variable {n : ℕ}

def outputWeight (i : Index n) : ℕ := n+n - (finSumFinEquiv i).val

private def scaleExpr (x : Index n → ℂ) : FcExpr (Index n) → ℂ[X]
  | .const a => C a
  | .var i => X ^ inputWeight i * C (x i)
  | .add p q => scaleExpr x p + scaleExpr x q
  | .mul p q => scaleExpr x p * scaleExpr x q

private theorem scaleExpr_eval (x : Index n → ℂ) (p : FcExpr (Index n)) (t : ℂ) :
    (scaleExpr x p).eval t = p.eval (scaleInputs t x) := by
  induction p <;>
    simp only [scaleExpr, FcExpr.eval, eval_C, eval_mul, eval_pow, eval_X, eval_add,
      scaleInputs, *]

/-- The coefficient of index i in (F), viewed as a polynomial in t after
the weighted substitution in the inputs. -/
def scaledCoeff (z : ℂ) (x : Index n → ℂ) (i : Index n) : ℂ[X] :=
  scaleExpr x (expressions n z i)

theorem scaledCoeff_eval (z : ℂ) (x : Index n → ℂ) (i : Index n) (t : ℂ) :
    (scaledCoeff z x i).eval t = mapCoeff n z (scaleInputs t x) i := by
  rw [scaledCoeff, scaleExpr_eval, mapCoeff_eq]

/-- Each individual coefficient satisfies an exact scaling identity for every t ≠ 0. -/
theorem mapCoeff_scale (z : ℂ) (x : Index n → ℂ) (i : Index n) {t : ℂ} (ht : t ≠ 0) :
    mapCoeff n z (scaleInputs t x) i =
    t ^ outputWeight i * ((weightedSite n z x).coeff (finSumFinEquiv i).val).eval t⁻¹ := by
  let j := (finSumFinEquiv i).val
  have h := congrArg (fun p : ℂ[X] => p.coeff j) (site_scale n z x (mul_inv_cancel₀ ht))
  simp only [comp_C_mul_X_coeff, ← C_pow, coeff_C_mul, coeff_map, coe_evalRingHom] at h
  apply mul_right_cancel₀ (pow_ne_zero j ht)
  rw [mapCoeff, h, mul_right_comm, ← pow_add]
  rw [outputWeight, Nat.sub_add_cancel (finSumFinEquiv i).isLt.le]

/-- Clearing a possibly larger power than needed gives an extra factor
of X on the reflected side. -/
private theorem reflect_eq {f g : ℂ[X]} {d D : ℕ} (hf : f.natDegree ≤ D) (hd : d ≤ D)
    (h : ∀ t : ℂ, t ≠ 0 → f.eval t = t^d * g.eval t⁻¹) :
    reflect D f = X^(D-d) * g := by
  apply eq_of_infinite_eval_eq
  apply (Set.finite_singleton (0 : ℂ)).infinite_compl.mono
  intro r hr
  have hr' : r ≠ 0 := hr
  let : Invertible r⁻¹ := invertibleOfNonzero (inv_ne_zero hr')
  have he := eval₂_reflect_mul_pow (RingHom.id ℂ) r⁻¹ D f hf
  rw [eval₂_id, eval₂_id, invOf_eq_inv, inv_inv, h _ (inv_ne_zero hr'), inv_inv] at he
  change (reflect D f).eval r = _
  apply mul_right_cancel₀ (pow_ne_zero D (inv_ne_zero hr'))
  rw [he, eval_mul, eval_pow, eval_X]
  have hp : r⁻¹ ^ D = r⁻¹ ^ (D-d) * r⁻¹ ^ d := by rw [← pow_add, Nat.sub_add_cancel hd]
  rw [hp, inv_pow r (D-d)]
  field_simp

private theorem degree_reflect {f g : ℂ[X]} {d : ℕ}
    (h : ∀ t : ℂ, t ≠ 0 → f.eval t = t^d * g.eval t⁻¹) :
    f.natDegree ≤ d ∧ reflect d f = g := by
  have hd : f.natDegree ≤ d := by
    by_contra! hi
    have he := congrArg (fun p : ℂ[X] => p.eval 0) (reflect_eq le_rfl hi.le h)
    simp only [eval_mul, eval_pow, eval_X, zero_pow (Nat.sub_ne_zero_of_lt hi), zero_mul,
      ← coeff_zero_eq_eval_zero, coeff_reflect, revAt_zero, coeff_natDegree] at he
    have hf := leadingCoeff_eq_zero.mp he
    rw [hf, natDegree_zero] at hi
    exact (Nat.not_lt_zero d) hi
  exact ⟨hd, by simpa using reflect_eq hd le_rfl h⟩

theorem scaledCoeff_degree (z : ℂ) (x : Index n → ℂ) (i : Index n) :
    (scaledCoeff z x i).natDegree ≤ outputWeight i ∧
    reflect (outputWeight i) (scaledCoeff z x i) =
      (weightedSite n z x).coeff (finSumFinEquiv i).val :=
  degree_reflect fun t ht => (scaledCoeff_eval z x i t).trans (mapCoeff_scale z x i ht)

/-- The part of weight 2n-j of the coefficient of s^j in the actual site
polynomial is precisely the coefficient of s^j in the top polynomial. -/
theorem scaledCoeff_top {η : ℝ} (hη : 0 < η) (x : Index n → ℂ) (i : Index n) :
    (scaledCoeff (Complex.cosh η) x i).coeff (outputWeight i) =
      (fcTop (Real.exp η) (Q n x) (T n x)).coeff (finSumFinEquiv i).val := by
  rw [← weightedSite_zero n hη x, coeff_map, coe_evalRingHom,
    ← (scaledCoeff_degree _ x i).2, ← coeff_zero_eq_eval_zero, coeff_reflect, revAt_zero]

private theorem weightedSite_high (z : ℂ) (x : Index n → ℂ) (j : ℕ) (hj : n+n ≤ j) :
    (weightedSite n z x).coeff j = C ((X ^ (n+n) : ℂ[X]).coeff j) := by
  apply eq_of_infinite_eval_eq
  apply (Set.finite_singleton (0 : ℂ)).infinite_compl.mono
  intro r hr
  have hr' : r ≠ 0 := hr
  have hc := congrArg (fun p : ℂ[X] => p.coeff j) (site_scale n z x (inv_mul_cancel₀ hr'))
  simp only [comp_C_mul_X_coeff, ← C_pow, coeff_C_mul, coeff_map, coe_evalRingHom] at hc
  change ((weightedSite n z x).coeff j).eval r = _
  rw [eval_C, coeff_X_pow]
  obtain ⟨hm,hd⟩ := site_leading n z (scaleInputs r⁻¹ x)
  apply mul_left_cancel₀ (pow_ne_zero (n+n) (inv_ne_zero hr'))
  rw [← hc]
  rcases eq_or_lt_of_le hj with rfl | hj
  · have hm' := hm.coeff_natDegree
    rw [hd] at hm'
    rw [hm', ite_eq_left rfl, mul_one, one_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hj), ite_eq_right hj.ne', mul_zero, zero_mul]

/-- The simultaneous vanishing of the specified highest-weight coefficients
of the original map forces every input coefficient to vanish. -/
theorem scaledCoeff_fiber {η : ℝ} (hη : 0 < η) (x : Index n → ℂ)
    (h : ∀ i, (scaledCoeff (Complex.cosh η) x i).coeff (outputWeight i) = 0) :
    x = 0 := by
  have hout : fcTop (Real.exp η) (Q n x) (T n x) = X ^ (2*n) := by
    rw [two_mul]
    ext j
    by_cases hj : j < n+n
    · let i : Index n := finSumFinEquiv.symm ⟨j,hj⟩
      have hc := (scaledCoeff_top hη x i).symm.trans (h i)
      rw [coeff_X_pow, ite_eq_right hj.ne]
      simpa only [i, Equiv.apply_symm_apply] using hc
    · rw [← weightedSite_zero n hη x, coeff_map, weightedSite_high _ x j (le_of_not_gt hj),
        coe_evalRingHom, eval_C]
  obtain ⟨hm,hd⟩ := Q_leading n x
  have ht : T n x = 0 ∨ (T n x).natDegree < n :=
    or_iff_not_imp_left.mpr (fun hne => (natDegree_lt_iff_degree_lt hne).mpr (T_degree_lt n x))
  obtain ⟨hq,ht⟩ := fcTop_fiber (Real.one_lt_exp_iff.mpr hη) hm hd ht hout
  funext i
  cases i with
  | inl j =>
    have he : (Q n x).coeff j.val = x (.inl j) := input_low n 1 (x ∘ Sum.inl) j
    rw [← he, hq, coeff_X_pow, ite_eq_right j.isLt.ne]
    rfl
  | inr j =>
    have he : (T n x).coeff j.val = x (.inr j) := input_low n 0 (x ∘ Sum.inr) j
    rw [← he, ht, coeff_zero]
    rfl

end XXZ.Step37.FcWronskian
