import XXZ.PhaseFourIntRay

/-! Back substitution in the reciprocal Baxter polynomial.  Comparing
the coefficient of Y^(n-i) recovers 4^(n-i) [x^i]Q without division. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Integral
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
variable {n : ℕ}

theorem sums (p : Line n) (b : Word n) :
    ∑ k ∈ range (2*n+1),
      C ((normalizedBaxter n p.q k *ᵥ p.v) b) * X^k =
        Step37.FcWronskian.A n p.w * C (p.v b) := by
  apply Polynomial.funext
  intro y
  have h := congrFun (p.eigen_A y) b
  simp only [Step61.Fixed.Comparison.A,sum_mulVec,smul_mulVec,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,Line.baxter] at h
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  simpa only [mul_comm] using h

theorem eigen (k : ℕ) (hk : k ≤ 2*n) (p : Line n) :
    normalizedBaxter n p.q k *ᵥ p.v = ((Step37.FcWronskian.A n p.w).coeff k) • p.v := by
  ext1 b
  have h := congrArg (fun q : ℂ[X] => q.coeff k) (sums p b)
  simp only [finsetSum_coeff,coeff_C_mul_X_pow,coeff_mul_C] at h
  simpa [mem_range.mpr (show k < 2*n+1 by omega)] using h

theorem baxter (k : ℕ) (hk : k ≤ 2*n) :
    represented (n:=n) (fun p => (Step37.FcWronskian.A n p.w).coeff k) := by
  refine ⟨fun z => normalizedBaxter n (exp (-z)) k,⟨?_,eigen k hk⟩,?_⟩
  · intro i j z
    exact ((numeric_meromorphic _ z).inv).mul (numeric_meromorphic (cleared n k i j) z)
  intro i j
  refine ⟨cleared n k i j,denominator n k,denominator_trailing n k,fun t ht =>
    ⟨denominator_ne_complex n k (exp_ne_zero _) (norm_exp_small ht),?_⟩⟩
  rw [div_eq_inv_mul]
  rfl

def basis (n i : ℕ) : ℤ[X] := X^(n-i) * ((X-1)^2)^i

theorem unit (i : ℕ) : (basis n i).coeff (n-i) = 1 := by
  rw [basis,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self,coeff_zero_eq_eval_zero]
  simp

theorem vanish {i j : ℕ} (h : i < j) (hj : j ≤ n) :
    (basis n i).coeff (n-j) = 0 := by
  rw [basis,coeff_X_pow_mul',ite_eq_right (by omega)]

theorem expansion (w : Index n → ℂ) :
    Step37.FcWronskian.A n w =
    ∑ i ∈ range (n+1), C (4^(n-i)*(Q n w).coeff i) * (basis n i).map (Int.castRingHom ℂ) := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_univ.diff (Set.finite_singleton (0:ℂ))).mono
  intro y hy
  have hn : y ≠ 0 := hy.2
  simp only [Set.mem_setOf_eq]
  rw [A_eval n w hn]
  conv_lhs => rhs;rw [eval_eq_sum_range,(Q_leading n w).2]
  rw [Finset.mul_sum,eval_finsetSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he := mem_range.mp hi
  simp only [basis,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_one,eval_mul,eval_pow,eval_X,eval_sub,eval_one,eval_C]
  have ht : (4*y)^n=(4*y)^(n-i)*(4*y)^i := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
  rw [ht,div_pow,mul_pow _ _ (n-i)]
  field_simp

theorem eqn (p : Line n) (j : Fin n) :
    (Step37.FcWronskian.A n p.w).coeff (n-j.val) =
    4^(n-j.val)*p.w (.inl j) +
      ∑ i ∈ (range (n+1)).filter (j.val < ·),
        4^(n-i)*(Q n p.w).coeff i*((basis n i).coeff (n-j.val):ℂ) := by
  rw [expansion,finsetSum_coeff]
  simp only [coeff_C_mul,coeff_map,Int.coe_castRingHom]
  rw [←sum_filter_add_sum_filter_not _ (fun i => j.val < i),add_comm]
  congr 1
  rw [sum_eq_single j.val]
  · rw [Q,input_low,unit,Int.cast_one,mul_one];rfl
  · intro i hi he
    simp only [mem_filter,mem_range,not_lt] at hi
    rw [vanish (by omega : i < j.val) (by omega : j.val ≤ n),Int.cast_zero,mul_zero]
  intro h
  exact False.elim (h (mem_filter.mpr ⟨mem_range.mpr (by omega),lt_irrefl _⟩))

theorem q_integral (j : Fin n) :
    represented (n:=n) (fun p => 4^(n-j.val)*p.w (.inl j)) := by
  induction j using WellFoundedGT.induction with
  | ind j ih =>
    have hh (i) (hi : i ∈ (range (n+1)).filter (j.val < ·)) :
        represented (n:=n) (fun p => 4^(n-i)*(Q n p.w).coeff i) := by
      simp only [mem_filter,mem_range] at hi
      rcases eq_or_lt_of_le (show i ≤ n by omega) with rfl | h
      · simp only [tsub_self,pow_zero,one_mul,Q,input_top];exact represented.one
      have he (p : Line n) : (Q n p.w).coeff i = p.w (.inl ⟨i,h⟩) :=
        input_low n 1 _ ⟨i,h⟩
      simp_rw [he]
      exact ih ⟨i,h⟩ hi.2
    have hc := (baxter (n:=n) (n-j.val) (by omega)).sub
      (represented.sum _ fun i hi => (hh i hi).mul
        (represented.const ((basis n i).coeff (n-j.val))))
    simpa only [eqn,add_sub_cancel_right] using hc

end XXZ.Step65.Integral
end
