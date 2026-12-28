import Bridge.LinesBasis

/-! Reflection of the polynomial at complementary angles. The coefficient
map depends only on the boundary convention and degree. Its evaluation
and action on TQ solutions use the reflection identities of FlipIXBasis. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Filter Matrix
open Complex (I)
open Q.Generic.ABA.Limit.Negative
  (reflectPer reflectOpen phaseQ phaseQ_ne perEigen openEigen hyperbolicScale)
open scoped Topology Real ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {M L : ℕ} {per : Bool} {t b d : ℝ} {f : ℂ → ℂ} {q : Fin (M+1) → ℂ}

def flipQ (per : Bool) (q : Fin (M+1) → ℂ) : Fin (M+1) → ℂ :=
  if per then reflectPer 1 (phaseQ (π * I) M) q else reflectOpen 1 q

theorem flipQ_smul (per : Bool) (c : ℂ) (q : Fin (M+1) → ℂ) :
    flipQ per (c • q) = c • flipQ per q := by
  funext i
  cases per
  · simp only [flipQ, Bool.false_eq_true, ite_false, reflectOpen, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · simp only [flipQ, ite_true, reflectPer, Pi.smul_apply, smul_eq_mul]
    exact mul_left_comm _ _ _

def flipQLinear (per : Bool) : (Fin (M+1) → ℂ) →ₗ[ℂ] (Fin (M+1) → ℂ) where
  toFun := flipQ per
  map_smul' := flipQ_smul per
  map_add' q q' := by
    funext i
    cases per <;> simp [flipQ, reflectOpen, reflectPer, mul_add, Finset.sum_add_distrib]

theorem flipQ_continuous (per : Bool) : Continuous (flipQ (M:=M) per) :=
  (flipQLinear (M:=M) per).toContinuousLinearMap.continuous

theorem flipQ_analytic (per : Bool) (q : Fin (M+1) → ℂ) :
    AnalyticAt ℝ (flipQ per) q :=
  ((flipQLinear (M:=M) per).toContinuousLinearMap.restrictScalars ℝ).analyticAt q

private theorem s_one : Q.Generic.ABA.Limit.s 1 = Complex.sinh := by
  funext u
  rw [Q.Generic.ABA.Limit.s_ne one_ne_zero]
  simp

private theorem c_one : Q.Generic.ABA.Limit.c 1 = Complex.cosh := by
  funext u
  simp [Q.Generic.ABA.Limit.c]

theorem flipQ_solution (h : (equation per L M t b d f).RealSolution q) :
    (equation per L M (π - t) (if per then b + π * L else -b) (-d)
      (fun u => (if per then (-1:ℂ)^M else -1) * f (-u))).RealSolution (flipQ per q) := by
  have e : (π:ℂ) * I - I * t = I * ((π - t : ℝ) : ℂ) := by push_cast; ring
  have hy := Q.Generic.ABA.Limit.Negative.hyperbolic
  cases per
  · have hp : (Q.openEnds L M (Q.Generic.ABA.Limit.s 1) (Q.Generic.ABA.Limit.c 1)
        f (I*t) b d).RealSolution q := by
      rw [s_one, c_one]; exact h
    have hr := hy.open_solution hyperbolicScale hp
    rw [e, s_one, c_one] at hr
    simp only [Bool.false_eq_true, ite_false, neg_one_mul]
    exact hr
  · have ee : Q.twist (b + π * L + π * L) = Q.twist b := by
      rw [show b + π * L + π * L = b + ((L:ℤ):ℝ) * (2*π) by push_cast; ring,
        TBA.Bridge.Lines.twist_shift]
    have hp : (Q.periodic L M (Q.Generic.ABA.Limit.s 1) (Q.Generic.ABA.Limit.c 1)
        f (I*t) (Q.twist (b + π * L + π * L))).RealSolution q := by
      rw [s_one, c_one, ee]; exact h
    have hr := hy.per_solution hyperbolicScale hp
    rw [e, s_one, c_one] at hr
    exact hr

theorem flipQ_eval (per : Bool) (L : ℕ) (t b d : ℝ) (f : ℂ → ℂ) (q : Fin (M+1) → ℂ) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ x,
      (equation per L M (π - t) (if per then b + π * L else -b) (-d)
        (fun u => (if per then (-1:ℂ)^M else -1) * f (-u))).eval (flipQ per q) x =
        κ * (equation per L M t b d f).eval q (π * I - x) := by
  have hy := Q.Generic.ABA.Limit.Negative.hyperbolic
  cases per
  · have he := hy.eval_open L q f (openEigen f) (I*t) (I * ((π - t : ℝ) : ℂ)) b d (-b) (-d)
    rw [s_one, c_one] at he
    exact ⟨1, one_ne_zero, fun x => congrFun he x⟩
  · have he := hy.eval_per L (phaseQ (π * I) M) q f (perEigen M f) (I*t)
      (I * ((π - t : ℝ) : ℂ)) (Q.twist b) (Q.twist (b + π * L))
    rw [s_one, c_one] at he
    exact ⟨_, phaseQ_ne _ _, fun x => congrFun he x⟩

/-- In either hyperbolic basis, reality of the function implies reality
of every coefficient by linear independence. -/
theorem realSolution_coeff (h : (equation per L M t b d f).RealSolution q)
    (j : Fin (M+1)) : conj (q j) = q j := by
  let D := equation per L M t b d f
  have hP (w : ℂ) (i : Fin (M+1)) : D.P (conj w) i = conj (D.P w i) := by
    have e : conj w / 2 = conj (w/2) := by rw [map_div₀, Q.conjugate_two]
    cases per <;> simp only [D, equation, Bool.false_eq_true, ite_false, ite_true, Q.periodic,
      Q.openEnds, e, Complex.sinh_conj, Complex.cosh_conj, map_mul, map_pow]
  have he (w : ℂ) : D.eval (fun i => conj (q i)) w = D.eval q w := by
    calc
      _ = conj (D.eval q (conj w)) := by
        simp [Q.Equation.eval, dotProduct, hP]
      _ = D.eval q w := by rw [← h.2.2, starRingEnd_self_apply]
  have hz : D.eval ((fun i => conj (q i)) - q) = 0 := by
    funext w
    rw [Q.Equation.eval, dotProduct_sub, ← Q.Equation.eval, ← Q.Equation.eval, he, sub_self]
    rfl
  exact congrFun (sub_eq_zero.mp (independent per L M t b d f _ hz)) j

theorem realSolution_chart (h : (equation per L M t b d f).RealSolution q)
    {j : Fin (M+1)} (hj : q j ≠ 0) :
    (equation per L M t b d f).RealSolution ((q j)⁻¹ • q) := by
  let D := equation per L M t b d f
  have he (w : ℂ) : D.eval ((q j)⁻¹ • q) w = (q j)⁻¹ * D.eval q w := by
    rw [Q.Equation.eval, dotProduct_smul, smul_eq_mul, Q.Equation.eval]
  change D.RealSolution _
  change D.RealSolution q at h
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    apply h.1
    funext w
    exact (mul_eq_zero.mp ((he w).symm.trans (congrFun hz w))).resolve_left (inv_ne_zero hj)
  · intro u
    rw [he, he, he, mul_left_comm (D.τ u), h.2.1]
    ring
  · intro w
    rw [he, he, h.2.2, map_mul, map_inv₀, realSolution_coeff h j]

/-- The index can be fixed before taking a sequence of nearby boundaries. -/
theorem flipQ_chart {t₀ : ℝ} {t b d : ℝ → ℝ} {f : ℝ → ℂ → ℂ}
    {q : ℝ → Fin (M+1) → ℂ} {j : Fin (M+1)} (hj : q t₀ j ≠ 0)
    (h : ∀ᶠ r in 𝓝 t₀, AnalyticAt ℝ q r ∧
      (equation per L M (t r) (b r) (d r) (f r)).RealSolution (q r)) :
    ∀ᶠ r in 𝓝 t₀, AnalyticAt ℝ (fun s => (q s j)⁻¹ • q s) r ∧
      ((q r j)⁻¹ • q r) j = 1 ∧
      (equation per L M (t r) (b r) (d r) (f r)).RealSolution ((q r j)⁻¹ • q r) := by
  have ha : AnalyticAt ℝ (fun r => q r j) t₀ := analyticAt_pi_iff.mp h.self_of_nhds.1 j
  filter_upwards [h, ha.continuousAt.eventually_ne hj] with r hr hne
  have har : AnalyticAt ℝ (fun s => q s j) r := analyticAt_pi_iff.mp hr.1 j
  exact ⟨(har.inv hne).smul hr.1, inv_mul_cancel₀ hne, realSolution_chart hr.2 hne⟩

#print axioms flipQ_smul
#print axioms flipQ_continuous
#print axioms flipQ_analytic
#print axioms flipQ_solution
#print axioms flipQ_eval
#print axioms realSolution_coeff
#print axioms realSolution_chart
#print axioms flipQ_chart
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
