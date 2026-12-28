import StringsIX.SpinImpJets
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.RealDeriv

/-! Replace each normalized row by the exponential of its linear
coefficient. The generators at different thermal steps are the same,
so the product of exponentials depends only on the sum of the shifts. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {n R d : ℕ}
open scoped Matrix.Norms.Operator
variable {I : Type} [Fintype I] [DecidableEq I]

def evolution (J : Square I ℂ) (b : ℂ) := NormedSpace.exp (b • J)

theorem at_time_zero (J : Square I ℂ) : evolution J 0 = 1 := by
  rw [evolution,zero_smul,NormedSpace.exp_zero]

theorem time_step (J : Square I ℂ) (x u : I) (b : ℂ) :
    HasDerivAt (fun t => evolution J t x u) ((evolution J b * J) x u) b := by
  let L := (Matrix.entryLinearMap ℂ ℂ x u).toContinuousLinearMap
  have h := hasDerivAt_exp_smul_const J b
  exact L.hasFDerivAt.comp_hasDerivAt b h

theorem time_analytic (J : Square I ℂ) (x u : I) :
    AnalyticAt ℂ (fun t => evolution J t x u) 0 :=
  Differentiable.analyticAt (fun b => (time_step J x u b).differentiableAt) 0

theorem time_product (J : Square I ℂ) (b : Variables n) :
    direct (fun i => evolution J (b i)) = evolution J (∑ i, b i) := by
  induction n with
  | zero => simp [direct,at_time_zero]
  | succ n ih =>
    rw [direct_succ,ih (fun i => b i.succ),Fin.sum_univ_succ,evolution,evolution,evolution,
      add_smul,Matrix.exp_add_of_commute _ _
        (((Commute.refl J).smul_left _).smul_right _)]

structure FirstOrder (P : ℂ → Square I ℂ) (J : Square I ℂ) : Prop where
  analytic : ∀ x u, AnalyticAt ℂ (fun t => P t x u) 0
  zero : P 0=1
  linear : ∀ x u, HasDerivAt (fun t => P t x u) (J x u) 0

def partitionC (J : Square I ℂ) (z : I → ℂ) (t : ℂ) :=
  Matrix.trace (Matrix.diagonal z * evolution J t)

theorem partition_analytic (J : Square I ℂ) (z : I → ℂ) : AnalyticAt ℂ (partitionC J z) 0 := by
  unfold partitionC
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul]
  exact Finset.analyticAt_fun_sum _ fun x _ => analyticAt_const.mul (time_analytic J x x)

theorem FirstOrder.same {P : ℂ → Square I ℂ} {J : Square I ℂ} (h : FirstOrder P J)
    (z : I → ℂ) (n : ℕ) :
    Same (fun b : Variables n => weighted z (fun i => P (b i)))
      (fun b => partitionC J z (∑ i, b i)) := by
  have e (b : Variables n) :
      partitionC J z (∑ i, b i) = weighted z (fun i => evolution J (b i)) := by
    rw [partitionC,weighted,time_product]
  simp only [e,weighted_sum]
  refine Same.sum univ (a:=fun x b => weight z x * ∏ i, P (b i) (x i).1 (x i).2)
    (b:=fun x b => weight z x * ∏ i, evolution J (b i) (x i).1 (x i).2) (fun x => ?_)
  refine (Same.scalar _).times ?_
  refine Same.product univ (a:=fun i b => P (b i) (x i).1 (x i).2)
    (b:=fun i b => evolution J (b i) (x i).1 (x i).2) (fun i => ?_)
  refine Same.single (h.analytic _ _) (time_analytic J _ _) ?_ ?_ i
  · rw [h.zero,at_time_zero]
  rw [(h.linear _ _).deriv,(time_step J _ _ 0).deriv,at_time_zero,one_mul]

def addShifts (n : ℕ) : Variables n →L[ℂ] ℂ :=
  ∑ i, ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin n => ℂ) i

theorem sum_jet {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (S : Finset (Fin n)) :
    Jets.mixed direction S (fun b => f (∑ i, b i)) 0 = iteratedDeriv S.card f 0 := by
  have h (x : Variables n) : addShifts n x = ∑ i, x i := by simp [addShifts]
  have e (i : Fin n) : addShifts n (direction i) = 1 := by
    rw [h];simp [direction]
  simp only [←h]
  rw [linear_jet _ _ _ _ (by rwa [map_zero]),map_zero]
  simp [e]

theorem restrict_jet {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => f t) 0 = iteratedDeriv k f 0 := by
  suffices iteratedDeriv k (fun t : ℝ => f t) =ᶠ[𝓝 (0:ℝ)]
      fun t : ℝ => iteratedDeriv k f t by simpa using this.self_of_nhds
  induction k with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    simp only [iteratedDeriv_succ]
    have h : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝 (0:ℝ)) (𝓝 (0:ℂ)) := by
      simpa using (Complex.continuous_ofReal.tendsto (0:ℝ))
    filter_upwards [ih.eventuallyEq_nhds,h.eventually (analytic_iterate hf k).eventually_analyticAt]
      with t ht hu
    rw [ht.deriv_eq]
    exact hu.differentiableAt.hasDerivAt.comp_ofReal.deriv

theorem jets_to_real {F : Variables n → ℂ} {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (h : Same F (fun b => f (∑ i, b i))) (S : Finset (Fin n)) :
    iteratedDeriv S.card (fun t : ℝ => f t) 0 = Jets.mixed direction S F 0 := by
  rw [h.equal,sum_jet hf,restrict_jet hf]

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.time_step
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.time_analytic
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.time_product
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.FirstOrder.same
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.sum_jet
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.restrict_jet
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.jets_to_real
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
end
