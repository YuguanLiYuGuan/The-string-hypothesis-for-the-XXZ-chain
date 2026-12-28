import AnnalsGibbs.FuseVIIResult
import AnnalsGibbs.ReorderContinuous

/-! The scalar recursion defines holomorphic functions even at the
zeros of the shifted Q values. The remaining denominators were shown
nonzero off the imaginary axis for real physical parameters. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Complex Finset
set_option maxHeartbeats 400000
variable (e : Ends) {v : ℂ} {τ : ℂ → ℂ}

theorem b_analytic (g : ℝ) (v : ℂ) : AnalyticAt ℂ (e.b g) v := by
  rw [show e.b g = Q.Generic.ABA.Open.b (Q.Generic.ABA.Open.ratio e.α g) from
    funext fun z => (Q.Generic.ABA.Open.boundary_ratio e.α g z).symm]
  unfold Q.Generic.ABA.Open.b
  fun_prop

theorem B_analytic (v : ℂ) : AnalyticAt ℂ e.B v :=
  (e.b_analytic e.plus v).mul (e.b_analytic e.minus v)

theorem u_analytic (v : ℂ) (j : ℕ) : AnalyticAt ℂ (fun z => e.u z j) v := by unfold u; fun_prop

theorem r_analytic (hv : v.re ≠ 0) (j : ℕ) : AnalyticAt ℂ (fun z => e.r z j) v := by
  apply Finset.analyticAt_fun_prod
  intro k _
  exact ((e.B_analytic _).comp (e.u_analytic v k)).div
    ((e.B_analytic _).comp (e.u_analytic v k).neg) (e.reflected_ne hv k)

theorem coeff_analytic (hv : v.re ≠ 0) (j : ℕ) :
    AnalyticAt ℂ (fun z => e.coeff z j) v := by
  unfold coeff
  exact ((e.r_analytic hv j).mul (by unfold u; fun_prop)).div
    ((e.B_analytic _).comp (e.u_analytic v j).neg) (e.reflected_ne hv j)

theorem edge_analytic (hv : v.re ≠ 0) (L j : ℕ) :
    AnalyticAt ℂ (fun z => e.edge L z j) v := by
  unfold edge
  exact (e.coeff_analytic hv j).mul (by unfold u; fun_prop)

theorem upper_analytic (hv : v.re ≠ 0) (L j : ℕ) :
    AnalyticAt ℂ (fun z => e.upper L z j) v := by
  have h₁ : AnalyticAt ℂ (fun z => sinh (2*e.u z (j+1))) v := by unfold u; fun_prop
  have h₂ := (e.B_analytic _).comp (e.u_analytic v j)
  have h₃ : AnalyticAt ℂ (fun z => sinh (e.u z (j+1)) ^ (2*L)) v := by unfold u; fun_prop
  have h₄ : AnalyticAt ℂ (fun z => sinh (2*e.u z j + e.η)) v := by unfold u; fun_prop
  exact ((h₁.mul h₂).mul h₃).div h₄ (e.pivot_ne hv j)

theorem lower_analytic (hv : v.re ≠ 0) (L j : ℕ) :
    AnalyticAt ℂ (fun z => e.lower L z j) v := by
  have h₁ : AnalyticAt ℂ (fun z => sinh (2*e.u z j)) v := by unfold u; fun_prop
  have h₂ := (e.B_analytic _).comp (e.u_analytic v (j+1)).neg
  have h₃ : AnalyticAt ℂ (fun z => sinh (e.u z j) ^ (2*L)) v := by unfold u; fun_prop
  have h₄ : AnalyticAt ℂ (fun z => sinh (2*e.u z j + e.η)) v := by unfold u; fun_prop
  exact ((h₁.mul h₂).mul h₃).div h₄ (e.pivot_ne hv j)

theorem spec_analytic (hv : v.re ≠ 0) (ht : ∀ z, AnalyticAt ℂ τ z) (L i m : ℕ) :
    AnalyticAt ℂ (fun z => e.spec L τ z i m) v := by
  unfold spec
  induction m using Nat.twoStepInduction with
  | zero => simp only [value_zero]; exact analyticAt_const
  | one => simp only [value_one]; exact e.edge_analytic hv _ _
  | more m ih ih' =>
    simp only [value_step,Function.comp_apply]
    exact ((((ht _).comp (e.u_analytic v (i+m))).mul ih').sub
      ((e.upper_analytic hv L (i+m)).mul ih)).div (e.lower_analytic hv L (i+m)) (e.lower_ne hv L (i+m))

variable {U : Set ℂ}

theorem P_holomorphic (hv : ∀ v ∈ U, v.re ≠ 0) (ht : ∀ z, AnalyticAt ℂ τ z) (L D : ℕ) :
    DifferentiableOn ℂ (e.P L D τ) U := by
  intro z hz
  have h := hv z hz
  exact (((e.spec_analytic h ht L 0 D).mul (e.spec_analytic h ht L 1 D)).div
    ((e.edge_analytic h L 0).mul (e.edge_analytic h L D))
    (mul_ne_zero (e.edge_ne h L 0) (e.edge_ne h L D))).differentiableAt.differentiableWithinAt

theorem X_holomorphic (hv : ∀ v ∈ U, v.re ≠ 0) (ht : ∀ z, AnalyticAt ℂ τ z) (L M : ℕ) :
    DifferentiableOn ℂ (e.X L M τ) U := by
  intro z hz
  have h := hv z hz
  exact ((e.spec_analytic h ht L 1 (M+1)).div
    (e.edge_analytic h L 0) (e.edge_ne h L 0)).differentiableAt.differentiableWithinAt

#print axioms spec_analytic
#print axioms P_holomorphic
#print axioms X_holomorphic
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end
