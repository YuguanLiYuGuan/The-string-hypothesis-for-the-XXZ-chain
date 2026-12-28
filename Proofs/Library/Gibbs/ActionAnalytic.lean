import AnnalsGibbs.ActionRTT

/-! Analytic dependence of the periodic transfer matrix and the
finite coefficient system for Q, including at zero anisotropy. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA
variable {L : ℕ}

def equation (M : ℕ) (η : ℂ) (θ : Fin L → ℂ) (z : ℂ) : Equation (Fin (M+1)) :=
  ⟨η,0,fun u => ∏ j, sinh (u + η - θ j), fun u => z * ∏ j, sinh (u - θ j),
    fun w j => sinh (w/2)^j.val * cosh (w/2)^(M-j.val)⟩

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {η z : X → ℂ} {θ : X → Fin L → ℂ} {x : X}
  (he : AnalyticAt ℂ η x) (ht : ∀ j, AnalyticAt ℂ (fun t => θ t j) x)
  (hz : AnalyticAt ℂ z x)

include he ht
set_option maxHeartbeats 600000 in
theorem analytic_site {u : X → ℂ} (hu : AnalyticAt ℂ u x)
    (i : Fin L) (a b : Bool) (s r : Word L) :
    AnalyticAt ℂ (fun t => S i (η t) (u t - θ t i) a b s r) x := by
  have h := analyticAt_sinh.comp (hu.sub (ht i))
  have h' := analyticAt_sinh.comp ((hu.sub (ht i)).add he)
  have h'' := analyticAt_sinh.comp he
  cases a <;> cases b <;>
    simp only [S,Block.full,Block.site,of_apply,Bool.false_eq_true,ite_false,ite_true,
      Matrix.smul_apply,smul_eq_mul,diagonal_apply]
  · split_ifs
    · exact h
    · exact h'
    · exact analyticAt_const
  · exact h''.mul analyticAt_const
  · exact h''.mul analyticAt_const
  · split_ifs
    · exact h'
    · exact h
    · exact analyticAt_const

theorem analytic_row {u : X → ℂ} (hu : AnalyticAt ℂ u x)
    (l : List (Fin L)) (a b : Bool) (s r : Word L) :
    AnalyticAt ℂ (fun t => T l (η t) (θ t) (u t) a b s r) x := by
  induction l generalizing a s with
  | nil =>
    simp only [T_nil]
    exact analyticAt_const
  | cons i l ih =>
    simp only [T_cons,Matrix.mul_apply,Matrix.sum_apply]
    apply Finset.analyticAt_fun_sum
    intro j _
    apply Finset.analyticAt_fun_sum
    intro m _
    exact (analytic_site he ht hu i a j s m).mul (ih j m)

include hz
theorem analytic_transfer_joint {u : X → ℂ} (hu : AnalyticAt ℂ u x)
    (M : ℕ) (l : List (Fin L)) (m n : Sector L M) :
    AnalyticAt ℂ (fun t => transfer M l (η t) (θ t) (z t) (u t) m n) x :=
  (analytic_row he ht hu l false false m.val n.val).add
    (hz.mul (analytic_row he ht hu l true true m.val n.val))

theorem analytic_transfer (M : ℕ) (l : List (Fin L)) (u : ℂ) (m n : Sector L M) :
    AnalyticAt ℂ (fun t => transfer M l (η t) (θ t) (z t) u m n) x :=
  analytic_transfer_joint he ht hz analyticAt_const M l m n

theorem analytic_equation (M : ℕ) :
    AnalyticFactors (K := ℂ) (fun t => equation M (η t) (θ t) (z t)) x := by
  have h (j : Fin (M+1)) {f : X → ℂ} (hf : AnalyticAt ℂ f x) :
      AnalyticAt ℂ (fun t => sinh (f t/2)^j.val * cosh (f t/2)^(M-j.val)) x :=
    ((analyticAt_sinh.comp (hf.div analyticAt_const two_ne_zero)).pow _).mul
      ((analyticAt_cosh.comp (hf.div analyticAt_const two_ne_zero)).pow _)
  constructor
  · intro u j
    exact h j (f := fun t => 2*u + η t) (analyticAt_const.add he)
  · intro u j
    have ha : AnalyticAt ℂ (fun t => ∏ i, sinh (u + η t - θ t i)) x :=
      Finset.analyticAt_fun_prod _ fun i _ => analyticAt_sinh.comp
        ((analyticAt_const.add he).sub (ht i))
    have hd : AnalyticAt ℂ (fun t => ∏ i, sinh (u - θ t i)) x :=
      Finset.analyticAt_fun_prod _ fun i _ => analyticAt_sinh.comp (analyticAt_const.sub (ht i))
    exact (ha.mul (h j (f := fun t => 2*u - η t) (analyticAt_const.sub he))).add
      ((hz.mul hd).mul (h j (f := fun t => 2*u + 3*η t)
        (analyticAt_const.add (analyticAt_const.mul he))))

#print axioms analytic_site
#print axioms analytic_row
#print axioms analytic_transfer_joint
#print axioms analytic_transfer
#print axioms analytic_equation
end XXZ.AnnalsGibbs.Q.Generic.ABA
end
