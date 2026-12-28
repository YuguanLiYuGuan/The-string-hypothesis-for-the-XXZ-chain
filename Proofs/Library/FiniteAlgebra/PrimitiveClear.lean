import XXZ.PhaseThreePrimitiveSplit

/-! Step 60, values §1. Clear the powers of q in the projection onto
the order, and take determinants of the resulting change of coordinates.
Multiplying all test matrices by a power of q preserves the first
nonzero coefficient of their trace determinant. -/

noncomputable section
open Polynomial Matrix Filter
namespace XXZ.Step61.Fixed.Comparison
open Step33 Step37

variable {n : ℕ} {a : OrderBasis n} {B : Family n} {p : Word n → Form n} {t : ℕ}

def scaled (k : ℕ) (B : Family n) : Family n := fun i => (X^k : ℤ[X]) • B i

theorem trailingCoeff_scaled (k : ℕ) (B : Family n) :
    (traceGram (scaled k B)).trailingCoeff = (traceGram B).trailingCoeff := by
  have he : traceGram (scaled k B) =
      (X : ℤ[X]) ^ ((k+k) * Fintype.card (Word n)) * traceGram B := by
    unfold traceGram
    rw [pow_mul, ← Matrix.det_smul]
    apply congrArg Matrix.det
    apply Matrix.ext
    intro i j
    rw [Matrix.of_apply, Matrix.smul_apply, Matrix.of_apply]
    simp only [scaled, smul_mul_assoc, mul_smul_comm, Matrix.trace_smul,
      smul_eq_mul, pow_add, mul_assoc]
  rw [he, trailingCoeff_mul, trailingCoeff_X_pow, one_mul]

theorem minor_scaled_eval (k : ℕ) (B : Family n) (q : ℚ) (f g : Word n → Word n) :
    ((minor (scaled k B) f g).map (Int.castRingHom ℚ)).eval q =
      (q^k)^Fintype.card (Word n) * minor (test q B) f g := by
  let φ := (Polynomial.evalRingHom q).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
  change φ _ = _
  unfold minor
  rw [RingHom.map_det, ← Matrix.det_smul]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  simp [RingHom.mapMatrix_apply, φ, scaled, test, Polynomial.map_mul, Polynomial.map_pow]

def transition (t : ℕ) (p : Word n → Form n) (B : Family n) :
    Matrix (Word n) (Word n) ℚ[X] :=
  Matrix.of fun i j => ∑ u, ∑ v, ((B j u v).map (Int.castRingHom ℚ)) *
    lift t (p i (Matrix.single u v 1))

theorem transition_eval
    (ht : ∀ i u v, (p i (Matrix.single u v 1)).natDegree ≤ t)
    (B : Family n) {q : ℚ} (hq : q ≠ 0) (i j : Word n) :
    ((transition t p B) i j).eval q =
      q^t * coeffAt (q+q⁻¹) (p i) (test q B j) := by
  simp only [transition, Matrix.of_apply, eval_finsetSum, eval_mul,
    eval_lift (ht _ _ _) hq, coeffAt, test, Matrix.map_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem transition_factor
    (hp : ∀ i j, p i (matrices a j) = if j = i then 1 else 0)
    (ht : ∀ i u v, (p i (Matrix.single u v 1)).natDegree ≤ t)
    {q : ℚ} (hq : q ≠ 0)
    (hB : ∀ j, test q B j ∈ Submodule.span ℚ (Set.range (value (q+q⁻¹) a)))
    (f g : Word n → Word n) :
    (q^t)^Fintype.card (Word n) * minor (test q B) f g =
      (minor (matrices a) f g).eval (q+q⁻¹) * (transition t p B).det.eval q := by
  let φ := Polynomial.evalRingHom (q+q⁻¹)
  let ψ := Polynomial.evalRingHom q
  change _ = φ _ * ψ _
  unfold minor
  rw [← Matrix.det_smul, RingHom.map_det, RingHom.map_det, ← Matrix.det_mul]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  have he := congrArg (fun M => M (f i) (g i)) (coeffAt_span (q+q⁻¹) hp (hB j))
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, value, Matrix.map_apply] at he
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    RingHom.mapMatrix_apply, Matrix.map_apply, φ, ψ, coe_evalRingHom,
    transition_eval ht B hq]
  rw [← he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem minors_cleared
    (hp : ∀ i j, p i (matrices a j) = if j = i then 1 else 0)
    (ht : ∀ i u v, (p i (Matrix.single u v 1)).natDegree ≤ t)
    (hB : InSpan a B) {m : ℕ}
    (hd : ∀ f g, (minor (matrices a) f g).natDegree ≤ m * Fintype.card (Word n))
    (f g : Word n → Word n) :
    (minor (scaled (m+t) B) f g).map (Int.castRingHom ℚ) =
      (transition t p B).det * lift (m * Fintype.card (Word n)) (minor (matrices a) f g) := by
  apply eq_of_infinite_eval_eq
  apply frequently_cofinite_iff_infinite.mp
  apply Filter.Eventually.frequently
  have hn : ∀ᶠ q : ℚ in cofinite, q ≠ 0 := by simp
  filter_upwards [hB, hn] with q hq hne
  rw [minor_scaled_eval, eval_mul, eval_lift (hd f g) hne, pow_add, mul_pow,
    mul_assoc, transition_factor hp ht hne hq, pow_mul]
  ring

end XXZ.Step61.Fixed.Comparison
