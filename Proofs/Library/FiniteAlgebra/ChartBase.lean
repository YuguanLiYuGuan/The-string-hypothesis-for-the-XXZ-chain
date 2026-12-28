import XXZ.PhaseThreeChartInverse

/-! Step 61 count §6. At r=0 the two blocks each have n
coordinates. The second polynomial has zero leading coefficient,
so unscaling its coefficients has determinant c^n. Polynomial
interpolation at the fixed sample points gives an affine output
change independent of η. -/
noncomputable section
open Polynomial Complex Finset
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {n m k d : ℕ} {η : ℂ}

def original (n : ℕ) (η : ℂ) (x : Values n 0) : Values n 0 :=
  fun i => MvPolynomial.eval x (atSite (cosh η) n 0 i)

def unscaled (n : ℕ) (c : ℂ) : Values n 0 →ₗ[ℂ] Values n 0 :=
  Matrix.toLin' (Matrix.diagonal (Sum.elim (fun _ => 1) (fun _ => c)))

theorem det_unscaled (n : ℕ) (c : ℂ) : (unscaled n c).det = c^n := by
  rw [unscaled,LinearMap.det_toLin',Matrix.det_diagonal,Fintype.prod_sum_type]
  simp

theorem unscaled_apply (c : ℂ) (x : Values n 0) (i : Var n 0) :
    unscaled n c x i = Sum.elim (fun _ => 1) (fun _ => c) i * x i := by
  rw [unscaled,Matrix.toLin'_apply,Matrix.mulVec_diagonal]

def valueCast (n : ℕ) {a b : ℕ} (e : a = b) : Values n a ≃ₗ[ℂ] Values n b := by
  subst b
  exact LinearEquiv.refl _ _

theorem valueCast_coord {a b : ℕ} (e : a = b) (z : ℂ) (Q T : ℂ[X]) :
    valueCast n e (coord (n-a) (n+a) z Q T) = coord (n-b) (n+b) z Q T := by
  subst b
  rfl

def baseRaw (w : Normal n m k 0) (d : ℕ) (v : ℂ × Param n m k 0) : Values n 0 :=
  valueCast n (Nat.zero_mul m) (raw w d v)

theorem baseRaw_at (w : Normal n m k 0) (hm : 0 < m) (d : ℕ) (x : Param n m k 0) :
    AnalyticAt ℂ (baseRaw w d) (angle d m,x) :=
  ((valueCast n (Nat.zero_mul m)).toLinearMap.toContinuousLinearMap.analyticAt _).comp
    (raw_at w hm d x)

theorem baseRaw_flat {w : Normal n m k 0} {x v : Param n m k 0}
    (h : HasDerivAt (fun t : ℂ => baseRaw w d (angle d m,x + t • v)) 0 0) :
    HasDerivAt (fun t : ℂ => raw w d (angle d m,x + t • v)) 0 0 := by
  let e := valueCast n (Nat.zero_mul m)
  have h' := e.symm.toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0:ℂ) h
  rw [map_zero] at h'
  change HasDerivAt (fun t : ℂ => e.symm (e (raw w d (angle d m,x + t • v)))) 0 0 at h'
  simpa only [LinearEquiv.symm_apply_apply] using h'

theorem scaled_recovery (w : Normal n m k 0) (d : ℕ) (x : Param n m k 0) (η : ℂ) :
    valueCast n (Nat.zero_mul m) (recoverAt w d η x) =
      unscaled n (δ m η)⁻¹ (baseRaw w d (η,scaleParam (δ m η) x)) := by
  have hq : qMove w d 1 (scaleParam (δ m η) x) = qMove w d (δ m η) x := by
    simp [qMove,q0,scaleParam,smul_eq_C_mul]
  have ht : tMove w d η 1 (scaleParam (δ m η) x) = tMove w d η (δ m η) x := by
    simp [tMove,t0,v0,scaleParam,smul_eq_C_mul]
  rw [baseRaw,raw,recoverAt,valueCast_coord,valueCast_coord]
  dsimp only
  rw [hq,ht]
  funext i
  rw [unscaled_apply]
  rcases i with j|j
  · simp [coord]
  have hj : j.val ≠ n := (show j.val < n from j.isLt).ne
  simp [coord,hj,coeff_C_mul]

def baseIndex (n : ℕ) : Var n 0 ≃ Limit.Id n :=
  finSumFinEquiv.trans (finCongr (show n-0+(n+0) = 2*n by omega))

def baseCoeffs (x : Values n 0) : Limit.Point n := fun i => x ((baseIndex n).symm i)

theorem base_segment (x : Values n 0) (i : Var n 0) :
    Limit.segment n n 0 (baseCoeffs x) i = x i := by
  rw [Limit.segment,dite_eq_left (show eqIndex i < 2*n from (baseIndex n i).isLt)]
  exact congrArg x ((baseIndex n).symm_apply_apply i)

def basePoly (n : ℕ) : Values n 0 →ₗ[ℂ] ℂ[X] where
  toFun x := Limit.monicValue 0 (2*n) (baseCoeffs x) - X^(2*n)
  map_add' := by
    intro x y
    ext i
    by_cases hi : i < 2*n
    · simp [Limit.monic_coeff,Limit.monicVar,Limit.variableAt,hi,hi.ne,
        baseCoeffs,coeff_X_pow]
    · simp [Limit.monic_coeff,Limit.monicVar,hi,coeff_X_pow]
  map_smul' := by
    intro c x
    ext i
    by_cases hi : i < 2*n
    · simp [Limit.monic_coeff,Limit.monicVar,Limit.variableAt,hi,hi.ne,
        baseCoeffs,coeff_X_pow]
    · simp [Limit.monic_coeff,Limit.monicVar,hi,coeff_X_pow]

def baseOffset (n : ℕ) : Limit.Point n := sample n (X^(2*n))

theorem basePoly_eval (x : Values n 0) :
    evalMap n (basePoly n x) + baseOffset n = target (baseCoeffs x) := by
  funext i
  simp [evalMap,basePoly,baseOffset,target,sample]

theorem base_injective (n : ℕ) : Function.Injective ((evalMap n).comp (basePoly n)) := by
  intro x y he
  have h : target (baseCoeffs x) = target (baseCoeffs y) := by
    rw [←basePoly_eval,←basePoly_eval]
    exact congrArg (· + baseOffset n) he
  have hf (v : Limit.Point n) := Limit.monic_deg 0 (2*n) v
  have ht (v : Limit.Point n) : (Limit.monicValue 0 (2*n) v).coeff (2*n) = 1 := by
    simp [Limit.monic_coeff,Limit.monicVar]
  have hh := recover (hf (baseCoeffs x)).2.le (hf (baseCoeffs y)).2.le
    ((ht (baseCoeffs x)).trans (ht (baseCoeffs y)).symm) h
  have hc : baseCoeffs x = baseCoeffs y := by
    funext i
    simpa [Limit.monic_coeff,Limit.monicVar,Limit.variableAt,i.isLt] using
      congrArg (fun p => p.coeff i.val) hh
  funext i
  rw [←base_segment x i,←base_segment y i,hc]

def baseEquiv (n : ℕ) : Values n 0 ≃ₗ[ℂ] Limit.Point n :=
  LinearEquiv.ofBijective ((evalMap n).comp (basePoly n)) (by
    have hd : Module.finrank ℂ (Values n 0) = Module.finrank ℂ (Limit.Point n) := by
      rw [Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card]
      exact Fintype.card_congr (baseIndex n)
    exact ⟨base_injective n,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp (base_injective n)⟩)

theorem original_sample (hη : 0 < η.re) (x : Values n 0) :
    sample n (full (prodK (cosh η)) (diffK (cosh η)) x) =
      baseEquiv n (original n η x) + baseOffset n := by
  have h := (Nearby.full_iff (Nearby.outside hη) (Nat.zero_le n) x
    (baseCoeffs (original n η x))).mp (fun i => (base_segment (original n η x) i).symm)
  rw [h]
  exact (basePoly_eval _).symm

theorem cast_full {a b : ℕ} (e : a = b) (x : Values n a) (F G : Kernel) :
    full F G x = full F G (valueCast n e x) := by
  subst b
  rfl

theorem output_base (hm : 0 < m) (hη : 0 < η.re) (hk : k*m ≤ n)
    (w : Normal n m k 0) (d : ℕ) (x : Param n m k 0) :
    output w d (η,x) = baseEquiv n (original n η
      (unscaled n (δ m η)⁻¹ (baseRaw w d (η,scaleParam (δ m η) x)))) + baseOffset n := by
  rw [output_full hm hη hk (Nat.zero_le k),
    cast_full (Nat.zero_mul m) (recoverAt w d η x),original_sample hη,scaled_recovery]

/-! Analyticity at every η, including resonances. No inverse
of the moving diagonal coefficient is needed in this equal
degree case, since the degree-n term of S is set to zero. -/
namespace Family
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}
    {P Q : E → ℂ[X]} {z : E → ℂ}

private theorem C_at (ha : AnalyticAt ℂ z x) : Family (fun v => C (z v)) x := by
  simpa using constMul ha (const 1)

private theorem power (h : Family P x) (k : ℕ) : Family (fun v => P v ^ k) x := by
  induction k with
  | zero => simp only [pow_zero]; exact const 1
  | succ k ih => simp only [pow_succ];exact ih.mul h

private theorem argSum_at (h : AnalyticAt ℂ z x) : Family (fun v => argSum (z v)) x :=
  (constMul (analyticAt_const.mul h) (const X)).add (C_at (h.sub analyticAt_const))

private theorem argProd_at (h : AnalyticAt ℂ z x) : Family (fun v => argProd (z v)) x :=
  power ((const X).sub (C_at (h.sub analyticAt_const).div_const)) 2

private theorem lucas_at (h : AnalyticAt ℂ z x) (hp : Family P x) (hq : Family Q x)
    (k : ℕ) : Family (fun v => lucas (z v) (P v) (Q v) k) x := by
  induction k using Nat.twoStepInduction with
  | zero => exact hp
  | one => exact hq
  | more k ih₀ ih₁ =>
    simp only [lucas]
    exact (ih₁.mul (argSum_at h)).sub (ih₀.mul (argProd_at h))

theorem products (h : AnalyticAt ℂ z x) (i j : ℕ) :
    Family (fun v => prodK (z v) i j) x ∧ Family (fun v => diffK (z v) i j) x := by
  have hp (k) : Family (fun v => Auxiliary.pos (z v) k) x :=
    lucas_at h (const 1) (constMul analyticAt_const (argSum_at h)) k
  have hn (k) : Family (fun v => Auxiliary.neg (z v) k) x :=
    lucas_at h (const 0) (const (1+X)) k
  have ha := power (argProd_at h)
  by_cases he : i ≤ j
  · simp only [prodK,diffK,ite_eq_left he]
    refine ⟨(ha i).mul (hp _),?_⟩
    simpa using (const 0).sub ((ha i).mul (hn (j-i)))
  simp only [prodK,diffK,ite_eq_right he]
  exact ⟨(ha j).mul (hp _),(ha j).mul (hn _)⟩

end Family

private theorem second_eq (n i : ℕ) (t : ℂ) : S n n t i = S n n 0 i := by
  by_cases hi : i = n <;> simp [S,hi]

set_option maxHeartbeats 700000 in
theorem analytic_original (n : ℕ) (η : ℂ) (x : Values n 0) :
    AnalyticAt ℂ (fun v : ℂ × Values n 0 => original n v.1 v.2) (η,x) := by
  let z := fun v : ℂ × Values n 0 => cosh v.1
  have hz : AnalyticAt ℂ z (η,x) := analyticAt_cosh.comp analyticAt_fst
  have hp (P : Polys n 0) :
      AnalyticAt ℂ (fun v : ℂ × Values n 0 => MvPolynomial.eval v.2 P) (η,x) :=
    AnalyticAt.aeval_mvPolynomial (f:=Prod.snd) (analyticAt_pi_iff.mp analyticAt_snd) P
  apply analyticAt_pi_iff.mpr
  intro i
  simp only [original,atSite,Auxiliary.site,Auxiliary.output,subTop,subTerm,Nat.sub_zero,Nat.add_zero,
    map_sum,map_mul,map_add,MvPolynomial.eval_C,second_eq]
  apply Finset.analyticAt_fun_sum
  intro m _
  apply Finset.analyticAt_fun_sum
  intro j _
  obtain ⟨ha,hb⟩ := Family.products hz j (m-j)
  exact ((hp _).mul (((ha.coeff _).mul (hp _)).mul (hp _))).add
    (((hb.coeff _).mul (hp _)).mul (hp _))


end XXZ.Step61.Chart
