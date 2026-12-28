import AnnalsGibbs.OpEqPolynomial
import AnnalsGibbs.ActionAnalytic

/-! Dependence on the independent boundary ratios, the site shifts,
the spectral parameter and η. The scalar equation and the matrix
after clearing denominators are analytic even at η=0. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Open
variable {L : ℕ} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {η p q : Z → ℂ} {θ : Z → Fin L → ℂ} {x : Z}

theorem analytic_boundary_weight {u : Z → ℂ} (hp : AnalyticAt ℂ p x)
    (hu : AnalyticAt ℂ u x) : AnalyticAt ℂ (fun z => b (p z) (u z)) x :=
  (analyticAt_cosh.comp hu).add (hp.mul (analyticAt_sinh.comp hu))

theorem analytic_bulk {u : Z → ℂ} (ht : ∀ i, AnalyticAt ℂ (fun z => θ z i) x)
    (hu : AnalyticAt ℂ u x) : AnalyticAt ℂ (fun z => bulk (θ z) (u z)) x :=
  Finset.analyticAt_fun_prod _ fun i _ =>
    (analyticAt_sinh.comp (hu.sub (ht i))).mul (analyticAt_sinh.comp (hu.add (ht i)))

variable (he : AnalyticAt ℂ η x) (ht : ∀ i, AnalyticAt ℂ (fun z => θ z i) x)
  (hp : AnalyticAt ℂ p x) (hq : AnalyticAt ℂ q x)
include he ht hp hq

theorem analytic_equation (M : ℕ) :
    AnalyticFactors (K := ℂ) (fun z => equation M (η z) (θ z) (p z) (q z)) x := by
  have h (j : Fin (M+1)) {f : Z → ℂ} (hf : AnalyticAt ℂ f x) :
      AnalyticAt ℂ (fun z => (sinh (f z/2)^2)^j.val) x :=
    ((analyticAt_sinh.comp (hf.div analyticAt_const two_ne_zero)).pow 2).pow _
  have hends {u : Z → ℂ} (hu : AnalyticAt ℂ u x) :
      AnalyticAt ℂ (fun z => ends (p z) (q z) (u z)) x :=
    (analytic_boundary_weight hp hu).mul (analytic_boundary_weight hq hu)
  constructor
  · intro u j
    exact h j (f := fun z => 2*u + η z) (analyticAt_const.add he)
  intro u j
  have ha : AnalyticAt ℂ (fun z => r (η z) u * ends (p z) (q z) u * bulk (θ z) (u+η z)) x :=
    ((analyticAt_sinh.comp ((analyticAt_const.add he).add he)).mul
      (hends analyticAt_const)).mul (analytic_bulk ht (analyticAt_const.add he))
  have hd : AnalyticAt ℂ (fun z => sinh (u+u) * ends (p z) (q z) (-u-η z) * bulk (θ z) u) x :=
    (analyticAt_const.mul (hends (analyticAt_const.sub he))).mul (analytic_bulk ht analyticAt_const)
  exact (ha.mul (h j (f := fun z => 2*u - η z) (analyticAt_const.sub he))).add
    (hd.mul (h j (f := fun z => 2*u + 3*η z) (analyticAt_const.add (analyticAt_const.mul he))))

set_option maxHeartbeats 1000000 in
theorem analytic_transfer_joint {u : Z → ℂ} (hu : AnalyticAt ℂ u x)
    (M : ℕ) (l : List (Fin L)) (m n : Sector L M) :
    AnalyticAt ℂ (fun z => transfer M l (η z) (θ z) (p z) (q z) (u z) m n) x := by
  have hprod (a c : Bool) : AnalyticAt ℂ (fun z =>
      (T l (η z) (θ z) (u z) a c * back l (η z) (θ z) (u z) c a) m.val n.val) x := by
    simp only [Matrix.mul_apply]
    apply Finset.analyticAt_fun_sum
    intro i _
    exact (ABA.analytic_row he ht hu l a c m.val i).mul
      (ABA.analytic_row (θ := fun z => -θ z) he (fun j => (ht j).neg) hu l.reverse c a i n.val)
  have hdiag (a : Bool) : AnalyticAt ℂ (fun z =>
      monodromy l (η z) (θ z) (q z) (u z) a a m.val n.val) x := by
    have h := ((analytic_boundary_weight hq hu).mul (hprod a false)).add
      ((analytic_boundary_weight hq hu.neg).mul (hprod a true))
    cases a
    · simp only [(diagonal _ _ _ _ _).1,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
      exact h
    · simp only [(diagonal _ _ _ _ _).2,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
      exact h
  exact ((analytic_boundary_weight hp (hu.add he)).mul (hdiag false)).add
    ((analytic_boundary_weight hp (hu.neg.sub he)).mul (hdiag true))

theorem analytic_transfer (M : ℕ) (l : List (Fin L)) (u : ℂ) (m n : Sector L M) :
    AnalyticAt ℂ (fun z => transfer M l (η z) (θ z) (p z) (q z) u m n) x :=
  analytic_transfer_joint he ht hp hq analyticAt_const M l m n

theorem analytic_cleared (M : ℕ) (l : List (Fin L)) (u : ℂ) (m n : Sector L M) :
    AnalyticAt ℂ (fun z => cleared M l (η z) (θ z) (p z) (q z) u m n) x :=
  (analyticAt_sinh.comp (analyticAt_const.add he)).mul
    (analytic_transfer he ht hp hq M l u m n)

#print axioms analytic_boundary_weight
#print axioms analytic_bulk
#print axioms analytic_equation
#print axioms analytic_transfer_joint
#print axioms analytic_transfer
#print axioms analytic_cleared
end XXZ.AnnalsGibbs.Q.Generic.ABA.Open
