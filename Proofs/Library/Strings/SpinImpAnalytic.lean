import StringsIX.SpinImpFirst
import StringsIX.SpinImpField

/-! Holomorphic dependence on y away from the zeros of g_d,
for each finite chain before taking a thermodynamic limit. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {n R d : ℕ}
open Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin
variable {W : Q.Weights} {m : ℕ}
variable {y : ℂ}

theorem fstA (p : ℂ × ℂ) : AnalyticAt ℂ Prod.fst p :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt p

theorem sndA (p : ℂ × ℂ) : AnalyticAt ℂ Prod.snd p :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt p

theorem analytic_pair (W : Q.Weights) (m : ℕ) (hy : Good W (m+1) y)
    (j k : Fin (m+1)) (x u : Pair) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => sectionB W p.2 p.1 j k x u) (0,y) := by
  let r := fun (p : ℂ × ℂ) (b : Bool) =>
    let v := (-p.2-(m+1:ℕ)*W.η)/2
    if b then v-p.1/4 else v+W.η+p.1/4
  have hs (v : ℂ) : AnalyticAt ℂ W.s v :=
    Differentiable.analyticAt (fun t => (W.deriv t).differentiableAt) v
  have hv : AnalyticAt ℂ (fun p : ℂ × ℂ => (-p.2-(m+1:ℕ)*W.η)/2) (0,y) :=
    ((sndA _).neg.sub analyticAt_const).div_const
  have h₁ : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1/4) (0,y) := (fstA _).div_const
  have hr (i : Bool) : AnalyticAt ℂ (fun p => r p i) (0,y) := by
    unfold r
    cases i
    · exact (hv.add analyticAt_const).add h₁
    exact hv.sub h₁
  have ht (i : Bool) (l : ℕ) : AnalyticAt ℂ (fun p => W.s (r p i + l*W.η)) (0,y) :=
    (hs _).comp ((hr i).add analyticAt_const)
  have hg : AnalyticAt ℂ (fun p : ℂ × ℂ => gFactor W (m+1) p.2) (0,y) :=
    ((phi_analytic W _).comp (f:=fun p : ℂ × ℂ => -p.2+(m+1:ℕ)*W.η) ((sndA _).neg.add analyticAt_const)).mul
      ((phi_analytic W _).comp (f:=fun p : ℂ × ℂ => -p.2-(m+1:ℕ)*W.η) ((sndA _).neg.sub analyticAt_const))
  suffices ∀ (l : List Bool) j x, AnalyticAt ℂ
      (fun p => ordered W.s m W.η (r p) l (slot k.val (Pi.single u 1)) j x) (0,y) from
    (this [false,true] j.val x).div hg (mul_ne_zero hy.1 hy.2)
  intro l
  induction l with
  | nil => intro j x; exact analyticAt_const
  | cons i l ih =>
    intro j x
    change AnalyticAt ℂ (fun p => localAction W.s m W.η (r p i) i
      (ordered W.s m W.η (r p) l (slot k.val (Pi.single u 1))) j x) (0,y)
    unfold localAction
    split_ifs <;> first
      | exact ((ht i _).mul (ih _ _)).add (analyticAt_const.mul (ih _ _))
      | exact ((ht i _).mul (ih _ _)).add analyticAt_const

theorem transfer_analytic (W : Q.Weights) (hy : Good W (m+1) y) (x u : Basis R (m+1)) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => transfer W p.2 p.1 x u) (0,y) := by
  simp only [transfer_eq,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    (analytic_pair W m hy x.2 u.2 i j).mul ?_
  exact (line_entire W x.1 u.1 (List.finRange R).reverse j i).comp
    (f:=Prod.fst) (x:=((0:ℂ),y)) (fstA _)

theorem analytic_partial {f : ℂ × ℂ → ℂ} {t : ℂ} (h : AnalyticAt ℂ f (t,y)) :
    AnalyticAt ℂ (fun z => deriv (fun b => f (b,z)) t) y := by
  have g : AnalyticAt ℂ (fun z => Jets.partialAt (1,0) f (t,z)) y :=
    (Jets.partial_analytic h (1,0)).comp (f:=fun z => (t,z)) (by fun_prop)
  apply g.congr
  have ht : Tendsto (fun z => (t,z)) (𝓝 y) (𝓝 (t,y)) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [ht.eventually h.eventually_analyticAt] with z hz
  have hd : HasDerivAt (fun b => (b,z)) (1,0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const _ _)
  exact (hz.differentiableAt.hasFDerivAt.comp_hasDerivAt t hd).deriv.symm

theorem generator_entry (W : Q.Weights) (hy : Good W (m+1) y) (x u : Basis R (m+1)) :
    AnalyticAt ℂ (fun z => J W z x u) y :=
  analyticAt_const.mul (analytic_partial (transfer_analytic W hy x u))

open scoped Matrix.Norms.Operator

theorem generator_analytic (R : ℕ) (W : Q.Weights) (hy : Good W (m+1) y) :
    AnalyticAt ℂ (fun z => J (R:=R) (d:=m+1) W z) y := by
  let I := Basis R (m+1)
  have he : (fun z => J (R:=R) (d:=m+1) W z) =
      fun z => ∑ p : I × I, J W z p.1 p.2 • (unitAt p : Square I ℂ) := by
    funext z
    exact expand_unit _
  rw [he]
  exact Finset.analyticAt_fun_sum _ fun p _ =>
    (generator_entry W hy p.1 p.2).smul analyticAt_const

theorem numerator_analytic (R : ℕ) (W : Q.Weights) (hy : Good W (m+1) y)
    (z : ℝ) (t : ℂ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ =>
      partitionC (J W p.2) (gibbs (jointField R m z)) p.1) (t,y) := by
  have ha := (generator_analytic R W hy).comp (f:=Prod.snd) (x:=(t,y)) (sndA _)
  have hb : AnalyticAt ℂ (fun p : ℂ × ℂ =>
      p.1 • J (R:=R) (d:=m+1) W p.2) (t,y) := (fstA (t,y)).smul ha
  have hc := (NormedSpace.exp_analytic _).comp hb
  simp only [partitionC,Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul]
  refine Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul ?_
  exact ((Matrix.entryLinearMap ℂ ℂ i i).toContinuousLinearMap.analyticAt _).comp hc

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.analytic_pair
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.transfer_analytic
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.analytic_partial
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.generator_entry
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.generator_analytic
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.numerator_analytic
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
end
