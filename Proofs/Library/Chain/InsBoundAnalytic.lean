import InsBoundCoupling

/-! Joint analyticity for complex coupling and field, at fixed anisotropy.
Fix the initial d spins and the initial spin of the next triple. The
field-dependent part then factors out of the interior integral, leaving
a finite sum of scalar exponentials times operators analytic in b. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass
open Filter MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
set_option maxHeartbeats 1300000
variable {d : ℕ} (D : Data d) (X : Physical d)

private def pick (i : Bits d × Bool) : Data d where
  allow x p := if x = i.1 ∧ p.1.2.2.2 = i.2 then D.allow x p else false
  output := D.output
  interaction := D.interaction
  last := D.last
  allow_measurable x := by
    by_cases hx : x = i.1
    · simp only [hx,true_and]
      exact Measurable.ite (measurable_fst.snd.snd.snd (measurableSet_singleton i.2))
        (D.allow_measurable _) measurable_const
    · simp only [hx,false_and,ite_false]
      exact measurable_const
  output_measurable := D.output_measurable
  interaction_measurable := D.interaction_measurable
  last_measurable := D.last_measurable

private def field (i : Bits d × Bool) (z : ℂ) :=
  (∏ j, Complex.exp (if i.1 j then z else 0)) * Complex.exp (if i.2 then z else 0)

private theorem term_field (b z Δ : ℂ) (x : Bits d) (p : Sample d) :
    term D X b z Δ x p = field (x,p.1.2.2.2) z * term D X b 0 Δ x p := by
  unfold term
  split
  · simp only [entry,field,ite_self,sub_eq_add_neg,zero_add,Complex.exp_add,
      Finset.prod_mul_distrib]
    ring
  · rw [mul_zero]

private theorem term_pick (b Δ : ℂ) (x : Bits d) (i : Bits d × Bool) (p : Sample d) :
    term (pick D i) X b 0 Δ x p =
      if x = i.1 ∧ p.1.2.2.2 = i.2 then term D X b 0 Δ x p else 0 := by
  by_cases h : x = i.1 ∧ p.1.2.2.2 = i.2
  · simp only [term,pick,entry,ite_eq_left h]
  · simp [term,pick,h]

private theorem kernel_pick (b Δ : ℂ) (i : Bits d × Bool) (p : Triple × Triple) :
    kernel (pick D i) X b 0 Δ p =
      if p.2.2.2 = i.2 then ∫ B, term D X b 0 Δ i.1 (p,B) ∂interiorLaw d else 0 := by
  unfold kernel
  rw [Finset.sum_eq_single i.1]
  · by_cases h : p.2.2.2 = i.2 <;> simp [term_pick,h]
  · intro x _ hx
    simp [term_pick,hx]
  · simp

private theorem kernel_field (b z Δ : ℂ) (p : Triple × Triple) :
    kernel D X b z Δ p =
      ∑ i : Bits d × Bool, field i z * kernel (pick D i) X b 0 Δ p := by
  rw [Fintype.sum_prod_type]
  unfold kernel
  refine Finset.sum_congr rfl fun x _ => ?_
  change (∫ B, term D X b z Δ x (p,B) ∂interiorLaw d) =
    ∑ a : Bool, field (x,a) z * kernel (pick D (x,a)) X b 0 Δ p
  simp_rw [kernel_pick, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _),← integral_const_mul]
  exact integral_congr_ae (.of_forall fun B => term_field D X b z Δ x (p,B))

private abbrev Space := Lp ℂ 2 (siteLaw.prod siteLaw)

private def rep (b z Δ : ℂ) : Space := (kernel_L2 D X b z Δ).toLp _

private theorem rep_field (b z Δ : ℂ) :
    rep D X b z Δ = ∑ i : Bits d × Bool, field i z • rep (pick D i) X b 0 Δ := by
  apply Lp.ext
  refine ((kernel_L2 D X b z Δ).coeFn_toLp.trans ?_).trans (Lp.coeFn_finsetSum _ _).symm
  refine EventuallyEq.trans (g := ∑ i : Bits d × Bool, field i z • kernel (pick D i) X b 0 Δ)
    (.of_eq ?_) ?_
  · funext p
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using kernel_field D X b z Δ p
  · refine eventuallyEq_sum fun i _ => ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [(kernel_L2 (pick D i) X b 0 Δ).coeFn_toLp] with p hp
    exact congrArg (field i z • ·) hp.symm

private theorem operator_field (b z Δ : ℂ) :
    operator D X b z Δ =
      ∑ i : Bits d × Bool, field i z • operator (pick D i) X b 0 Δ := by
  let L : Space →L[ℂ] (H →L[ℂ] H) := HilbertSchmidt.integralKernelCLM
  have he (A : Data d) (w : ℂ) : operator A X b w Δ = L (rep A X b w Δ) :=
    HilbertSchmidt.integralKernelL_congr _ (Lp.memLp (rep A X b w Δ))
      (kernel_L2 A X b w Δ).coeFn_toLp.symm
  simp only [he,rep_field D X b z Δ,map_sum,map_smul]

/-- The dependence on b and z is jointly analytic in the operator norm
even at b = 0. The legality test and path data are parameter independent. -/
theorem analytic_operator (Δ : ℂ) (v : ℂ × ℂ) :
    AnalyticAt ℂ (fun u : ℂ × ℂ => operator D X u.1 u.2 Δ) v := by
  simp_rw [operator_field D X]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have hf (a : Bool) : AnalyticAt ℂ (fun u : ℂ × ℂ =>
      Complex.exp (if a then u.2 else 0)) v := by
    cases a
    · change AnalyticAt ℂ (fun _ : ℂ × ℂ => Complex.exp 0) v
      exact analyticAt_const
    · exact ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt v).cexp'
  have hp : AnalyticAt ℂ (fun u : ℂ × ℂ => field i u.2) v := by
    exact (Finset.analyticAt_fun_prod _ (fun j _ => hf (i.1 j))).mul (hf i.2)
  exact hp.smul ((analytic_coupling_zero (pick D i) X Δ v.1).comp
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt v))

#print axioms analytic_operator

end XXZ.AnnalsGibbs.Original.Insertion
