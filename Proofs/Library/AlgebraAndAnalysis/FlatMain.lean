import XXZ.Paper93BFlatTop
import XXZ.PhaseThreeAngleIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import XXZ.PhaseThreeHilbertMain

section
/-! Highest weighted terms of the actual coordinate functions.
The private Horner recursion and reduction argument below match
XXZ.FcWeightTop, with complex q in place of exp of a positive real. -/
noncomputable section
open Polynomial XXZ.Step37.FcWronskian
namespace XXZ.Paper93B.Flat

private def scaledSum (z : ℂ) : ℂ[X][X] :=
  C (C (2*z)) * X + C (X * C (z-1))

private def scaledProd (z : ℂ) : ℂ[X][X] :=
  (X - C (X * C ((z-1)/2))) ^ 2

private def scaledReduce (z : ℂ) : (n : ℕ) → ℂ → (Fin n → ℂ) → ℂ[X][X] × ℂ[X][X]
  | 0, a, _ => (0, C (C a))
  | n+1, a, u =>
    let p := scaledReduce z n a (fun i => u i.succ)
    (scaledSum z * p.1 + p.2, C (C (u 0)) - scaledProd z * p.1)

private def specialSite (n : ℕ) (z : ℂ) (x : Index n → ℂ) : ℂ[X][X] :=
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
private theorem special_scale (n : ℕ) (z : ℂ) (x : Index n → ℂ) {t r : ℂ} (h : t*r = 1) :
    (site n z (scaleInputs t x)).comp (C t * X) =
      (C t)^(n+n) * (specialSite n z x).map (evalRingHom r) := by
  have hc : 1 + C t * X = C t * (C r + X) := by
    rw [mul_add, ← C.map_mul, h, C.map_one]
  obtain ⟨ha,hb⟩ := reduce_comp z h n 1 (x ∘ Sum.inl)
  obtain ⟨hd,he⟩ := reduce_comp z h n 0 (x ∘ Sum.inr)
  simp only [site, product, divided, specialSite, add_comp, mul_comp, pow_comp, sub_comp,
    one_comp, X_comp, sum_comp z h, prod_comp z h, hc,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
    map_C, map_X, coe_evalRingHom, eval_X]
  exact combine_scale _ _ _ _ _ _ _ _ _ _ _ _ n ha hb hd he

private theorem site_eq (n : ℕ) (z : ℂ) (x : Index n → ℂ) :
    weightedSite n z x = specialSite n z x := by
  apply Polynomial.ext
  intro j
  apply eq_of_infinite_eval_eq
  apply (Set.finite_singleton (0 : ℂ)).infinite_compl.mono
  intro r hr
  have hr' : r ≠ 0 := hr
  have he := (site_scale n z x (inv_mul_cancel₀ hr')).symm.trans
    (special_scale n z x (inv_mul_cancel₀ hr'))
  have hz := mul_left_cancel₀ (pow_ne_zero (n+n) (C_ne_zero.mpr (inv_ne_zero hr'))) he
  change ((weightedSite n z x).coeff j).eval r = ((specialSite n z x).coeff j).eval r
  simpa only [coeff_map,coe_evalRingHom] using congrArg (fun p : ℂ[X] => p.coeff j) hz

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
    (specialSite n z x).map (evalRingHom 0) =
      (Q n x).comp v * (Q n x).comp w +
      c * ((T n x).comp v * (Q n x).comp w - (T n x).comp w * (Q n x).comp v) := by
  have hs' := hs.trans (add_comm _ _)
  have hp' := hp.trans (mul_comm _ _)
  simp only [specialSite, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_sub, map_C, map_X, coe_evalRingHom, eval_X, map_zero, zero_add,
    hs, hp, Q, T, reduce_at hs hp, reduce_at hs' hp']
  rw [← hc]
  ring

theorem weighted_zero {n : ℕ} {q z : ℂ} (h : Allowed n q) (he : 2*z = q + q⁻¹)
    (x : Index n → ℂ) :
    (weightedSite n z x).map (evalRingHom 0) = topForm q (Q n x) (T n x) := by
  have hk := h.nz
  have hden := h.distinct
  rw [site_eq]
  apply specialize_site (v := C q * X) (w := C q⁻¹ * X) (c := C (q-q⁻¹)⁻¹)
  · simp [scaledSum, he, add_mul]
  · simp [scaledProd]
    rw [mul_mul_mul_comm, ← C.map_mul, mul_inv_cancel₀ hk, C.map_one, one_mul, pow_two]
  · have hs : C (q - q⁻¹) = C q - C q⁻¹ := by simp
    rw [← sub_mul, ← hs, ← mul_assoc, ← C.map_mul, inv_mul_cancel₀ hden, C.map_one, one_mul]

variable {n : ℕ} {q z : ℂ}

theorem scaled_top (h : Allowed n q) (he : 2*z = q + q⁻¹)
    (x : Index n → ℂ) (i : Index n) :
    (scaledCoeff z x i).coeff (outputWeight i) =
      (topForm q (Q n x) (T n x)).coeff (finSumFinEquiv i).val := by
  rw [← weighted_zero h he x, coeff_map, coe_evalRingHom,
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
theorem isolated (hq : Allowed n q) (he : 2*z = q + q⁻¹) (x : Index n → ℂ)
    (h : ∀ i, (scaledCoeff z x i).coeff (outputWeight i) = 0) :
    x = 0 := by
  have hout : topForm q (Q n x) (T n x) = X ^ (2*n) := by
    rw [two_mul]
    ext j
    by_cases hj : j < n+n
    · let i : Index n := finSumFinEquiv.symm ⟨j,hj⟩
      have hc := (scaled_top hq he x i).symm.trans (h i)
      rw [coeff_X_pow, ite_eq_right hj.ne]
      simpa only [i, Equiv.apply_symm_apply] using hc
    · rw [← weighted_zero hq he x, coeff_map, weightedSite_high _ x j (le_of_not_gt hj),
        coe_evalRingHom, eval_C]
  obtain ⟨hm,hd⟩ := Q_leading n x
  have ht : T n x = 0 ∨ (T n x).natDegree < n :=
    or_iff_not_imp_left.mpr (fun hne => (natDegree_lt_iff_degree_lt hne).mpr (T_degree_lt n x))
  obtain ⟨hq,ht⟩ := topForm_fiber hq hm hd ht hout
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

end XXZ.Paper93B.Flat
end
end

section
/-! Parameter X off the exceptional set in (2.1). No positivity or
genericity of q is imposed. -/
noncomputable section
open Finset Polynomial Complex
open XXZ.Arithmetic XXZ.Step65.Angle
namespace XXZ.Paper93B.Flat

/-- The complement of Eₙ in the X-plane. The polynomial ψ has the
reduced numerators of the manuscript, with denominator s. -/
def Regular (n : ℕ) (x : ℂ) : Prop :=
  x ≠ -2 ∧ x ≠ 2 ∧ ∀ s, 2 ≤ s → s ≤ n → (psi s).eval x ≠ 0

def discriminantFactors (n : ℕ) : ℂ[X] :=
  (X + 2) * (X - 2) * ∏ s ∈ Icc 2 n, psi s

theorem regular_iff {n : ℕ} {x : ℂ} :
    Regular n x ↔ (discriminantFactors n).eval x ≠ 0 := by
  simp only [discriminantFactors,eval_mul,eval_add,eval_sub,eval_X,eval_ofNat,
    eval_prod,mul_ne_zero_iff,prod_ne_zero_iff,mem_Icc,ne_eq,add_eq_zero_iff_eq_neg,
    sub_eq_zero,Regular,and_imp,and_assoc]

variable {n : ℕ} {x η : ℂ}

theorem Regular.angle (h : Regular n x) {j : ℕ} (hj : 0 < j) (hn : j ≤ n) :
    (polyC (angleQ j)).eval x ≠ 0 := by
  rw [← divisor_factor hj,eval_prod]
  refine prod_ne_zero_iff.mpr fun s hs => ?_
  exact h.2.2 s (XXZ.Step65.Angle.mem hs).1
    ((Nat.le_of_dvd hj (XXZ.Step65.Angle.mem hs).2.1).trans hn)

theorem Regular.sinh_ne (h : Regular n (2*cosh η)) : sinh η ≠ 0 := by
  intro hz
  have he := cosh_sq_sub_sinh_sq η
  rw [hz,zero_pow (by decide : 2 ≠ 0),sub_zero] at he
  rcases sq_eq_one_iff.mp he with he|he
  · exact h.2.1 (by rw [he,mul_one])
  · exact h.1 (by rw [he,mul_neg_one])

theorem Regular.exp_allowed (h : Regular n (2*cosh η)) : Allowed n (exp η) := by
  refine ⟨exp_ne_zero _,?_,?_⟩
  · rw [← exp_neg,← two_sinh]
    exact mul_ne_zero (by norm_num) h.sinh_ne
  intro j hj hn
  have ht := mul_ne_zero (h.angle hj hn) h.sinh_ne
  rw [angleQ_eval,Polynomial.Chebyshev.U_complex_cosh] at ht
  push_cast at ht
  rw [sub_add_cancel] at ht
  rw [inv_pow,← exp_nat_mul,← exp_neg,← two_sinh]
  exact mul_ne_zero (by norm_num) ht

theorem Regular.exists_q (h : Regular n x) : ∃ q : ℂ, Allowed n q ∧ x = q + q⁻¹ := by
  obtain ⟨z,hz⟩ := cos_surjective (x/2)
  have he : x = 2*cosh (z*I) := by rw [cosh_mul_I,hz]; ring
  rw [he] at h ⊢
  exact ⟨_,h.exp_allowed,by rw [two_cosh,exp_neg]⟩

end XXZ.Paper93B.Flat
end
end

section
/-! The finite free map at every fixed X off Eₙ, and the Hilbert series
of the quotient at the origin for its highest weighted equations. -/
noncomputable section
open Finset MvPolynomial
open XXZ.Step37 XXZ.Step37.FcWronskian XXZ.Step37.WeightedMap
open XXZ.Step37.WeightedMap.Graded
namespace XXZ.Paper93B.Flat

variable {n : ℕ} {x : ℂ}
local notation "A" => MvPolynomial (Index n) ℂ

theorem degree_bound (z : ℂ) (i : Index n) (k : ℕ) (h : outputWeight i < k) :
    weightedHomogeneousComponent inputWeight k (coordinate z i) = 0 := by
  apply MvPolynomial.funext
  intro a
  rw [component_eval,map_zero]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt ((scaledCoeff_degree _ _ _).1.trans_lt h)

theorem Regular.origin (h : Regular n x) (a : Index n → ℂ)
    (ha : ∀ i, eval a (leadingCoordinates n (x/2) i) = 0) : a = 0 := by
  obtain ⟨q,hq,he⟩ := h.exists_q
  refine isolated hq (z:=x/2) (by rw [show 2*(x/2)=x by ring,he]) a ?_
  exact fun i => (component_eval _ _ _ _).symm.trans (ha i)

theorem Regular.freedom (h : Regular n x) :
    Module.Finite (outputRing n (x/2)) (A) ∧ Module.Free (outputRing n (x/2)) (A) :=
  finite_free inputWeight outputWeight inputWeight_pos outputWeight_pos
    (coordinate (n:=n) (x/2)) (degree_bound _) h.origin

theorem Regular.independent (h : Regular n x) :
    AlgebraicIndependent ℂ (coordinate (n:=n) (x/2)) := by
  have := h.freedom.1
  exact WeightedMap.independent _

attribute [local instance] FractionRing.liftAlgebra

private theorem rank_eq (S T : Type) [CommRing S] [IsDomain S] [CommRing T] [IsDomain T]
    [Algebra S T] [Module.IsTorsionFree S T] :
    genericRank S T = Module.finrank S T :=
  IsFractionRing.finrank_eq S (FractionRing S) T (FractionRing T)

theorem Regular.rank (h : Regular n x) :
    Module.finrank (outputRing n (x/2)) (A) = (2*n).choose n := by
  have hr := rank_mul_weight inputWeight outputWeight inputWeight_pos outputWeight_pos
    (coordinate (n:=n) (x/2)) (degree_bound _) h.origin
  rw [rank_eq,inputWeight_prod,outputWeight_prod] at hr
  apply Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.factorial_pos n) 2)
  rw [hr,two_mul,sq,← mul_assoc,Nat.add_choose_mul_factorial_mul_factorial]

theorem Regular.basis (h : Regular n x) :
    Nonempty (Module.Basis (Fin ((2*n).choose n)) (outputRing n (x/2)) (A)) := by
  obtain ⟨hf,hu⟩ := h.freedom
  exact ⟨Module.finBasisOfFinrankEq _ _ h.rank⟩

def hilbertSeries (n : ℕ) (x : ℂ) :=
  series inputWeight (Ideal.span (Set.range (leadingCoordinates n (x/2))))

def factors (m : ℕ) : PowerSeries ℤ := ∏ i ∈ range m, factor (i+1)

private theorem descending (m : ℕ) :
    (∏ i : Fin m, factor (m-i.val)) = factors m := by
  rw [Fin.prod_univ_eq_prod_range (fun i => factor (m-i)),factors,
    ← prod_range_reflect (fun i => factor (i+1))]
  refine prod_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  exact congrArg factor (by omega)

theorem Regular.hilbert (h : Regular n x) :
    hilbertSeries n x * (factors n)^2 = factors (2*n) := by
  have hi : (∏ i : Index n, factor (inputWeight i)) = (factors n)^2 := by
    rw [Fintype.prod_sum_type]
    change (∏ i : Fin n, factor (n-i.val)) * (∏ i : Fin n, factor (n-i.val)) = _
    rw [descending,sq]
  have ho : (∏ i : Index n, factor (outputWeight i)) = factors (2*n) := by
    rw [two_mul]
    exact (Equiv.prod_comp finSumFinEquiv (fun i : Fin (n+n) => factor (n+n-i.val))).trans
      (descending (n+n))
  rw [← hi,← ho]
  exact top_hilbert inputWeight outputWeight inputWeight_pos outputWeight_pos
    (leadingCoordinates n (x/2)) (fun _ => weightedHomogeneousComponent_isWeightedHomogeneous _ _)
    h.origin

end XXZ.Paper93B.Flat
end
end

section
/-! The Hilbert series is the Gaussian binomial polynomial.
The recursion gives its degree and evaluation at 1 before any division. -/
noncomputable section
open Finset Polynomial
open XXZ.Step37.WeightedMap.Graded
namespace XXZ.Paper93B.Flat

def gaussian : ℕ → ℕ → ℤ[X]
  | 0, _ => 1
  | _+1, 0 => 1
  | a+1, b+1 => gaussian (a+1) b + X^(b+1) * gaussian a (b+1)
termination_by a b => a+b

theorem gaussian_one (a b : ℕ) : (gaussian a b).eval 1 = ((a+b).choose a : ℤ) := by
  induction a generalizing b with
  | zero => simp [gaussian]
  | succ a ih =>
    induction b with
    | zero => simp [gaussian]
    | succ b ib =>
      rw [gaussian,eval_add,eval_mul,eval_pow,eval_X,one_pow,one_mul,ib,ih,
        show a.succ+b.succ = (a.succ+b).succ by omega,
        show a+b.succ = a.succ+b by omega,Nat.choose_succ_succ,Nat.cast_add,add_comm]

theorem gaussian_ne (a b : ℕ) : gaussian a b ≠ 0 := by
  intro h
  have he := gaussian_one a b
  rw [h,eval_zero] at he
  exact (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right a b)).ne' : 
    ((a+b).choose a:ℤ) ≠ 0) he.symm

theorem gaussian_degree (a b : ℕ) : (gaussian a b).natDegree = a*b := by
  induction a generalizing b with
  | zero => simp [gaussian]
  | succ a ih =>
    induction b with
    | zero => simp [gaussian]
    | succ b ib =>
      have h : (X^(b+1) * gaussian a (b+1)).natDegree = (a+1)*(b+1) := by
        rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (gaussian_ne _ _),
          natDegree_X_pow,ih]
        ring
      rw [gaussian,natDegree_add_eq_right_of_natDegree_lt,h]
      rw [ib,h]
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self b) (Nat.succ_pos a)

private theorem factors_step (a : ℕ) :
    factors (a+1) = factors a * XXZ.Step37.WeightedMap.Graded.factor (a+1) := by rw [factors,factors,prod_range_succ]

private theorem combine (a b : ℕ) (p q : PowerSeries ℤ)
    (hu : p * factors (a+1) * factors b = factors (a+1+b))
    (hv : q * factors a * factors (b+1) = factors (a+(b+1))) :
    (p + PowerSeries.X^(b+1) * q) * factors (a+1) * factors (b+1) =
      factors (a+1+(b+1)) := by
  rw [show a+(b+1) = a+1+b by omega] at hv
  have he : XXZ.Step37.WeightedMap.Graded.factor (b+1) + PowerSeries.X^(b+1) * XXZ.Step37.WeightedMap.Graded.factor (a+1) =
      XXZ.Step37.WeightedMap.Graded.factor (a+1+b+1) := by
    rw [show a+1+b+1 = b+1+(a+1) by omega,XXZ.Step37.WeightedMap.Graded.factor,XXZ.Step37.WeightedMap.Graded.factor,XXZ.Step37.WeightedMap.Graded.factor,pow_add]
    ring
  rw [show a+1+(b+1) = a+1+b+1 by omega,factors_step (a+1+b),← he]
  calc
    _ = (p * factors (a+1) * factors b) * XXZ.Step37.WeightedMap.Graded.factor (b+1) +
        PowerSeries.X^(b+1) * (q * factors a * factors (b+1)) * XXZ.Step37.WeightedMap.Graded.factor (a+1) := by
      rw [factors_step a,factors_step b]
      ring
    _ = _ := by rw [hu,hv]; ring

theorem gaussian_series (a b : ℕ) :
    (gaussian a b : PowerSeries ℤ) * factors a * factors b = factors (a+b) := by
  induction a generalizing b with
  | zero => simp [gaussian,factors]
  | succ a ih =>
    induction b with
    | zero => simp [gaussian,factors]
    | succ b ib =>
      rw [gaussian,Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X]
      exact combine a b _ _ ib (ih _)

theorem Regular.polynomial {n : ℕ} {x : ℂ} (h : Regular n x) :
    hilbertSeries n x = (gaussian n n : PowerSeries ℤ) := by
  have hn : factors n ≠ 0 := by
    have he : PowerSeries.constantCoeff (factors n) = 1 := by
      simp [factors,XXZ.Step37.WeightedMap.Graded.factor,map_prod]
    exact fun hz => one_ne_zero (he.symm.trans (by rw [hz,map_zero]))
  apply mul_right_cancel₀ (pow_ne_zero 2 hn)
  rw [h.hilbert,sq,← mul_assoc,gaussian_series,two_mul]

theorem Regular.degree_value {n : ℕ} {x : ℂ} (h : Regular n x) :
    ∃ P : ℤ[X], hilbertSeries n x = (P : PowerSeries ℤ) ∧
      P.natDegree = n^2 ∧ P.eval 1 = ((2*n).choose n:ℤ) :=
  ⟨_,h.polynomial,by rw [gaussian_degree,sq],by rw [gaussian_one,two_mul]⟩

end XXZ.Paper93B.Flat
end
end
