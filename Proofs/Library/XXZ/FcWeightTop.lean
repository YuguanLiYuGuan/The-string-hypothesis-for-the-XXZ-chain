import XXZ.FcTop
import XXZ.FcWronskianDegree
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.LinearCombination

/-! Scaling in (F), finite.tex §Degree. We retain s as the outer variable
and use the inner variable r for the inverse of the scale t. The two
arguments are specified by their sum and product throughout. This allows
specialization at r = 0 before taking any coefficient of s. -/

noncomputable section
open Polynomial
namespace XXZ.Step37.FcWronskian

/-- Input coefficient of index j has weight n-j in both Q and T. -/
def inputWeight {n : ℕ} (i : Index n) : ℕ :=
  n - (Sum.elim id id i).val

def scaleInputs {n : ℕ} (t : ℂ) (x : Index n → ℂ) (i : Index n) : ℂ :=
  t ^ inputWeight i * x i

private def scaledSum (z : ℂ) : ℂ[X][X] :=
  C (C (2*z)) * X + C (X * C (z-1))

private def scaledProd (z : ℂ) : ℂ[X][X] :=
  (X - C (X * C ((z-1)/2))) ^ 2

private def scaledReduce (z : ℂ) : (n : ℕ) → ℂ → (Fin n → ℂ) → ℂ[X][X] × ℂ[X][X]
  | 0, a, _ => (0, C (C a))
  | n+1, a, u =>
    let p := scaledReduce z n a (fun i => u i.succ)
    (scaledSum z * p.1 + p.2, C (C (u 0)) - scaledProd z * p.1)

/-- The normalized site polynomial with sum 2zs+r(z-1), product
(s-r(z-1)/2)² and prefactor r+s multiplying the divided difference. -/
def weightedSite (n : ℕ) (z : ℂ) (x : Index n → ℂ) : ℂ[X][X] :=
  let q := scaledReduce z n 1 (x ∘ Sum.inl)
  let t := scaledReduce z n 0 (x ∘ Sum.inr)
  scaledProd z * q.1 ^ 2 + scaledSum z * q.1 * q.2 + q.2 ^ 2 +
    (C X + X) * (t.1 * q.2 - t.2 * q.1)

private theorem sum_comp (z : ℂ) {t r : ℂ} (h : t*r = 1) :
    (argSum z).comp (C t * X) = C t * (scaledSum z).map (evalRingHom r) := by
  simp only [argSum, scaledSum, add_comp, mul_comp, C_comp, X_comp,
    Polynomial.map_add, Polynomial.map_mul, map_C, map_X, coe_evalRingHom, eval_mul, eval_C, eval_X]
  rw [mul_add, ← C.map_mul, ← mul_assoc t, h, one_mul]
  ring

private theorem prod_comp (z : ℂ) {t r : ℂ} (h : t*r = 1) :
    (argProd z).comp (C t * X) = (C t)^2 * (scaledProd z).map (evalRingHom r) := by
  simp only [argProd, scaledProd, pow_comp, sub_comp, C_comp, X_comp,
    Polynomial.map_pow, Polynomial.map_sub, map_C, map_X, coe_evalRingHom, eval_mul, eval_C, eval_X]
  rw [← mul_pow, mul_sub, ← C.map_mul, ← mul_assoc t, h, one_mul]

private theorem reduce_comp (z : ℂ) {t r : ℂ} (h : t*r = 1)
    (n : ℕ) (a : ℂ) (u : Fin n → ℂ) :
    let p := reduce z n a (fun i => t^(n-i.val) * u i)
    let q := scaledReduce z n a u
    C t * p.1.comp (C t * X) = (C t)^n * q.1.map (evalRingHom r) ∧
    p.2.comp (C t * X) = (C t)^n * q.2.map (evalRingHom r) := by
  induction n with
  | zero => simp [reduce, scaledReduce]
  | succ n ih =>
    obtain ⟨hp,hq⟩ := ih (fun i => u i.succ)
    simp only [reduce, scaledReduce, Fin.val_succ, Nat.succ_sub_succ_eq_sub,
      Fin.val_zero, Nat.sub_zero, add_comp, mul_comp, sub_comp, C_comp,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, map_C,
      coe_evalRingHom, eval_C, sum_comp z h, prod_comp z h, C.map_mul, C.map_pow]
    constructor
    · linear_combination C t * (scaledSum z).map (evalRingHom r) * hp + C t * hq
    · rw [pow_comp, C_comp]
      linear_combination -C t * (scaledProd z).map (evalRingHom r) * hp

private theorem combine_scale (a b c d A B D E s p t x : ℂ[X]) (n : ℕ)
    (ha : t*a = t^n*A) (hb : b = t^n*B) (hc : t*c = t^n*D) (hd : d = t^n*E) :
    t^2*p*a^2 + t*s*a*b + b^2 + t*x*(c*b-d*a) =
    t^(n+n) * (p*A^2 + s*A*B + B^2 + x*(D*B-E*A)) := by
  calc
    _ = p*(t*a)^2 + s*(t*a)*b + b^2 + x*((t*c)*b-d*(t*a)) := by ring
    _ = _ := by rw [ha,hb,hc,hd,pow_add]; ring

/-- At tr=1 the specialization is exactly (F) evaluated at ts, with the
two inputs scaled by their weights and the output divided by t^(2n). -/
theorem site_scale (n : ℕ) (z : ℂ) (x : Index n → ℂ) {t r : ℂ} (h : t*r = 1) :
    (site n z (scaleInputs t x)).comp (C t * X) =
      (C t)^(n+n) * (weightedSite n z x).map (evalRingHom r) := by
  have hc : 1 + C t * X = C t * (C r + X) := by
    rw [mul_add, ← C.map_mul, h, C.map_one]
  obtain ⟨ha,hb⟩ := reduce_comp z h n 1 (x ∘ Sum.inl)
  obtain ⟨hd,he⟩ := reduce_comp z h n 0 (x ∘ Sum.inr)
  simp only [site, product, divided, weightedSite, add_comp, mul_comp, pow_comp, sub_comp,
    one_comp, X_comp, sum_comp z h, prod_comp z h, hc,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
    map_C, map_X, coe_evalRingHom, eval_X]
  exact combine_scale _ _ _ _ _ _ _ _ _ _ _ _ n ha hb hd he

private theorem reduce_at {z : ℂ} {v w : ℂ[X]}
    (hs : (scaledSum z).map (evalRingHom 0) = v+w)
    (hp : (scaledProd z).map (evalRingHom 0) = v*w)
    (n : ℕ) (a : ℂ) (u : Fin n → ℂ) :
    (input n a u).comp v =
      (scaledReduce z n a u).1.map (evalRingHom 0) * v +
      (scaledReduce z n a u).2.map (evalRingHom 0) := by
  induction n with
  | zero => simp [input, scaledReduce]
  | succ n ih =>
    simp only [input, scaledReduce, add_comp, mul_comp, X_comp, C_comp,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, map_C,
      coe_evalRingHom, eval_C, hs, hp, ih (fun i => u i.succ)]
    ring

private theorem specialize_site {z : ℂ} {v w c : ℂ[X]}
    (hs : (scaledSum z).map (evalRingHom 0) = v+w)
    (hp : (scaledProd z).map (evalRingHom 0) = v*w)
    (hc : c * (v-w) = X) (n : ℕ) (x : Index n → ℂ) :
    (weightedSite n z x).map (evalRingHom 0) =
      (Q n x).comp v * (Q n x).comp w +
      c * ((T n x).comp v * (Q n x).comp w - (T n x).comp w * (Q n x).comp v) := by
  have hs' := hs.trans (add_comm _ _)
  have hp' := hp.trans (mul_comm _ _)
  simp only [weightedSite, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_sub, map_C, map_X, coe_evalRingHom, eval_X, map_zero, zero_add,
    hs, hp, Q, T, reduce_at hs hp, reduce_at hs' hp']
  rw [← hc]
  ring

/-- At inverse scale zero the arguments are κs and κ⁻¹s. The factor s
cancels algebraically, so this is an identity in the polynomial ring. -/
theorem weightedSite_zero (n : ℕ) {η : ℝ} (hη : 0 < η) (x : Index n → ℂ) :
    (weightedSite n (Complex.cosh η) x).map (evalRingHom 0) =
      fcTop (Real.exp η) (Q n x) (T n x) := by
  let k : ℂ := Real.exp η
  have hk : k ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hk₁ := Real.one_lt_exp_iff.mpr hη
  have hden : k - k⁻¹ ≠ 0 := by
    simpa only [k, Complex.ofReal_sub, Complex.ofReal_inv] using
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr ((inv_lt_one_of_one_lt₀ hk₁).trans hk₁).ne')
  have he : 2*Complex.cosh η = k + k⁻¹ := by
    rw [Complex.two_cosh, Complex.exp_neg]
    simp only [k, Complex.ofReal_exp]
  apply specialize_site (v := C k * X) (w := C k⁻¹ * X) (c := C (k-k⁻¹)⁻¹)
  · simp [scaledSum, he, add_mul]
  · simp [scaledProd]
    rw [mul_mul_mul_comm, ← C.map_mul, mul_inv_cancel₀ hk, C.map_one, one_mul, pow_two]
  · have hs : C (k - k⁻¹) = C k - C k⁻¹ := by simp
    rw [← sub_mul, ← hs, ← mul_assoc, ← C.map_mul, inv_mul_cancel₀ hden, C.map_one, one_mul]

end XXZ.Step37.FcWronskian
