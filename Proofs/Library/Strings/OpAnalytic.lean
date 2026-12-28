import StringsIX.OpEdges

/-! All denominator exclusions for the scalar recurrence and the weights
reduce to one condition on the imaginary part.  These are the sine
counterparts of FuseVIIAnalytic and FuseVIIFamily. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.SineEnds
open Complex Finset
set_option maxHeartbeats 1000000
variable (e : SineEnds) {v : ℂ} {τ : ℂ → ℂ}

theorem b_analytic (g : ℝ) (v : ℂ) : AnalyticAt ℂ (e.b g) v := by
  rw [show e.b g = Q.Generic.ABA.Open.b (e.ratio g) from
    funext fun z => (e.boundary_ratio g z).symm]
  unfold Q.Generic.ABA.Open.b
  fun_prop

theorem B_analytic (v : ℂ) : AnalyticAt ℂ e.B v :=
  (e.b_analytic e.plus v).mul (e.b_analytic e.minus v)

theorem u_analytic (v : ℂ) (j : ℕ) : AnalyticAt ℂ (fun z => e.u z j) v := by unfold u; fun_prop

theorem r_analytic (hv : Real.sin (2*v.im) ≠ 0) (j : ℕ) : AnalyticAt ℂ (fun z => e.r z j) v := by
  apply Finset.analyticAt_fun_prod
  intro k _
  exact ((e.B_analytic _).comp (e.u_analytic v k)).div
    ((e.B_analytic _).comp (e.u_analytic v k).neg) (e.reflected_ne hv k)

theorem coeff_analytic (hv : Real.sin (2*v.im) ≠ 0) (j : ℕ) :
    AnalyticAt ℂ (fun z => e.coeff z j) v := by
  unfold coeff
  exact ((e.r_analytic hv j).mul (by unfold u; fun_prop)).div
    ((e.B_analytic _).comp (e.u_analytic v j).neg) (e.reflected_ne hv j)

theorem edge_analytic (hv : Real.sin (2*v.im) ≠ 0) (L j : ℕ) :
    AnalyticAt ℂ (fun z => e.edge L z j) v := by
  unfold edge
  exact (e.coeff_analytic hv j).mul (by unfold u; fun_prop)

theorem upper_analytic (hv : Real.sin (2*v.im) ≠ 0) (L j : ℕ) :
    AnalyticAt ℂ (fun z => e.upper L z j) v := by
  have h₁ : AnalyticAt ℂ (fun z => sinh (2*e.u z (j+1))) v := by unfold u; fun_prop
  have h₂ := (e.B_analytic _).comp (e.u_analytic v j)
  have h₃ : AnalyticAt ℂ (fun z => sinh (e.u z (j+1)) ^ (2*L)) v := by unfold u; fun_prop
  have h₄ : AnalyticAt ℂ (fun z => sinh (2*e.u z j + e.η)) v := by unfold u; fun_prop
  exact ((h₁.mul h₂).mul h₃).div h₄ (e.pivot_ne hv j)

theorem lower_analytic (hv : Real.sin (2*v.im) ≠ 0) (L j : ℕ) :
    AnalyticAt ℂ (fun z => e.lower L z j) v := by
  have h₁ : AnalyticAt ℂ (fun z => sinh (2*e.u z j)) v := by unfold u; fun_prop
  have h₂ := (e.B_analytic _).comp (e.u_analytic v (j+1)).neg
  have h₃ : AnalyticAt ℂ (fun z => sinh (e.u z j) ^ (2*L)) v := by unfold u; fun_prop
  have h₄ : AnalyticAt ℂ (fun z => sinh (2*e.u z j + e.η)) v := by unfold u; fun_prop
  exact ((h₁.mul h₂).mul h₃).div h₄ (e.pivot_ne hv j)

theorem spec_analytic (hv : Real.sin (2*v.im) ≠ 0) (ht : ∀ z, AnalyticAt ℂ τ z) (L i m : ℕ) :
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

theorem P_holomorphic (hv : ∀ v ∈ U, Real.sin (2*v.im) ≠ 0) (ht : ∀ z, AnalyticAt ℂ τ z) (L D : ℕ) :
    DifferentiableOn ℂ (e.P L D τ) U := by
  intro z hz
  have h := hv z hz
  exact (((e.spec_analytic h ht L 0 D).mul (e.spec_analytic h ht L 1 D)).div
    ((e.edge_analytic h L 0).mul (e.edge_analytic h L D))
    (mul_ne_zero (e.edge_ne h L 0) (e.edge_ne h L D))).differentiableAt.differentiableWithinAt


variable (e : SineEnds) {T : Type} [TopologicalSpace T]
  (V : T → ℂ) (hV : Continuous V) (hv : ∀ t, Real.sin (2*(V t).im) ≠ 0)

theorem b_continuous (g : ℝ) : Continuous (e.b g) :=
  continuous_iff_continuousAt.mpr fun v => (e.b_analytic g v).continuousAt

theorem B_continuous : Continuous e.B :=
  continuous_iff_continuousAt.mpr fun v => (e.B_analytic v).continuousAt

include hV hv

theorem coeff_continuous (j : ℕ) : Continuous fun t => e.coeff (V t) j :=
  continuous_iff_continuousAt.mpr fun t =>
    (e.coeff_analytic (hv t) j).continuousAt.comp hV.continuousAt

theorem weight_continuous (i m : ℕ) (a b : Fin (m+1)) :
    Continuous fun t => e.weight (V t) i m a b := by
  have hu (j : ℕ) : Continuous fun t => e.u (V t) j := by unfold u; fun_prop
  have hc (g : ℝ) (j : ℕ) : Continuous fun t => e.b g (e.u (V t) j) :=
    (e.b_continuous g).comp (hu j)
  have hd (g : ℝ) (j : ℕ) : Continuous fun t => e.b g (-e.u (V t) j) :=
    (e.b_continuous g).comp (hu j).neg
  have hn (g : ℝ) (j : ℕ) (t : T) : e.b g (e.u (V t) j) ≠ 0 :=
    e.b_ne _ (by rw [e.u_im]; exact hv t)
  have hr : Continuous fun t => e.r (V t) i :=
    continuous_iff_continuousAt.mpr fun t =>
      (e.r_analytic (hv t) i).continuousAt.comp hV.continuousAt
  have hs : Continuous fun t => sinh (2*e.u (V t) i + m*e.η) := by unfold u; fun_prop
  have ht := continuous_finsetProd (range m) fun k _ =>
    (hc e.minus (i+k)).mul (hc e.plus (i+k+1))
  have hb := continuous_finsetProd (range (m+1)) fun k _ =>
    e.B_continuous.comp (hu (i+k)).neg
  have hp : Continuous fun t => e.prefactor (V t) i m :=
    ((hr.mul hs).mul ht).div hb (fun t => prod_ne_zero_iff.mpr fun k _ =>
      e.reflected_ne (hv t) (i+k))
  have ha := continuous_finsetProd (range a.val) fun k _ =>
    (hd e.plus (i+(m-k))).div (hc e.plus (i+k+1)) (hn e.plus (i+k+1))
  have hl := continuous_finsetProd (range b.val) fun k _ =>
    (hd e.minus (i+k)).div (hc e.minus (i+(m-1-k))) (hn e.minus (i+(m-1-k)))
  exact (hp.mul ha).mul hl


#print axioms P_holomorphic
#print axioms coeff_continuous
#print axioms weight_continuous
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.SineEnds
end
