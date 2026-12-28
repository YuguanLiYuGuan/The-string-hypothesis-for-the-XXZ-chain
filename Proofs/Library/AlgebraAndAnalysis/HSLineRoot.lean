import XXZ.Paper93BHSJoint
import XXZ.BetheJointStability

/-! Analytic eigenvalues for a finite-dimensional parameter. The local
inverse argument is adapted from FcLiftedPencil and PhaseThreeFreeMotion,
retaining uniqueness in a neighbourhood of the graph. -/
noncomputable section
open Filter Set Metric Function Polynomial Matrix
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Paper93B.HS.Line
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem implicit_unique {P : E × ℂ → ℂ} {a : E} {b : ℂ}
    (ha : AnalyticAt ℂ P (a,b)) (he : P (a,b) = 0)
    (hn : fderiv ℂ P (a,b) (0,1) ≠ 0) :
    ∃ f : E → ℂ, AnalyticAt ℂ f a ∧ f a = b ∧
      (∀ᶠ z in 𝓝 a, P (z,f z) = 0) ∧
      (∀ᶠ p in 𝓝 (a,b), P p = 0 → f p.1 = p.2) := by
  let H (p : E × ℂ) := (p.1,P p)
  let d := fderiv ℂ P (a,b)
  let D : (E × ℂ) →L[ℂ] (E × ℂ) := (ContinuousLinearMap.fst ℂ E ℂ).prod d
  have hD : HasStrictFDerivAt H D (a,b) := hasStrictFDerivAt_fst.prodMk ha.hasStrictFDerivAt
  have hinj : Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    rintro ⟨x,y⟩ hv
    have hx : x = 0 := congrArg Prod.fst hv
    subst x
    have hy : d (0,y) = 0 := congrArg Prod.snd hv
    have hf : (0,y) = y • ((0:E),1) := by simp
    rw [hf,map_smul,smul_eq_mul,mul_eq_zero] at hy
    simp [hy.resolve_right hn]
  let i := (LinearEquiv.ofBijective D.toLinearMap
    ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  have hI : HasStrictFDerivAt H (i : (E × ℂ) →L[ℂ] (E × ℂ)) (a,b) := hD
  let u := hI.toOpenPartialHomeomorph H
  have hs : (a,b) ∈ u.source := hI.mem_toOpenPartialHomeomorph_source
  have hH : AnalyticAt ℂ H (a,b) := analyticAt_fst.prod ha
  have hi : AnalyticAt ℂ (u.symm : E × ℂ → E × ℂ) (H (a,b)) :=
    u.analyticAt_symm' hs hH hI.hasFDerivAt.fderiv
  have hh : H (a,b) = (a,0) := Prod.ext rfl he
  rw [hh] at hi
  let f := fun z : E => (u.symm (z,0)).2
  have hpair : AnalyticAt ℂ (fun z : E => (z,(0:ℂ))) a := analyticAt_id.prod analyticAt_const
  have hfirst : AnalyticAt ℂ f a := analyticAt_snd.comp (hi.comp (f := fun z : E => (z,0)) hpair)
  have hbase := u.left_inv hs
  change u.symm (H (a,b)) = (a,b) at hbase
  rw [hh] at hbase
  refine ⟨f,hfirst,congrArg Prod.snd hbase,?_,?_⟩
  · have ht := u.open_target.mem_nhds (u.map_source hs)
    change u.target ∈ 𝓝 (H (a,b)) at ht
    rw [hh] at ht
    have hc : ContinuousAt (fun z : E => (z,(0:ℂ))) a := by fun_prop
    filter_upwards [hc.preimage_mem_nhds ht] with z hz
    have hp : H (u.symm (z,0)) = (z,0) := u.right_inv hz
    have hp1 : (u.symm (z,0)).1 = z := congrArg Prod.fst hp
    change P (z, (u.symm (z,0)).2) = 0
    exact (congrArg (fun t => P (t,(u.symm (z,0)).2)) hp1.symm).trans (congrArg Prod.snd hp)
  · filter_upwards [u.open_source.mem_nhds hs] with p hp hroot
    have h := u.left_inv hp
    change u.symm (p.1,P p) = p at h
    rw [hroot] at h
    exact congrArg Prod.snd h

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional ℂ E] [DecidableEq ι] in
theorem analytic_entry {A : E → Matrix ι ι ℂ} {a : E} (ha : AnalyticAt ℂ A a) (i j : ι) :
    AnalyticAt ℂ (fun t => A t i j) a :=
  ((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.analyticAt _).comp ha

omit [FiniteDimensional ℂ E] in
theorem analytic_det {A : E → Matrix ι ι ℂ} {a : E} (ha : AnalyticAt ℂ A a) :
    AnalyticAt ℂ (fun t => (A t).det) a := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => analytic_entry ha (σ i) i)

def eqn (A : E → Matrix ι ι ℂ) (p : E × ℂ) := (p.2 • (1:Matrix ι ι ℂ) - A p.1).det

theorem root {A : E → Matrix ι ι ℂ} {d : ι → ℂ} {i : ι}
    (ha : AnalyticAt ℂ A 0) (h₀ : A 0 = diagonal d)
    (hd : ∀ j, d j = d i → j = i) :
    ∃ f : E → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = d i ∧
      (∀ᶠ t in 𝓝 (0:E), eqn A (t,f t) = 0) ∧
      (∀ᶠ p in 𝓝 ((0:E),d i), eqn A p = 0 → f p.1 = p.2) := by
  let Q := Lagrange.nodal Finset.univ d
  have hq (z : ℂ) : eqn A (0,z) = Q.eval z := by
    have hh : z • (1:Matrix ι ι ℂ) = diagonal (fun _ => z) := by
      ext a b
      by_cases h : a=b <;> simp [h]
    rw [eqn,h₀,hh,Matrix.diagonal_sub,Matrix.det_diagonal]
    exact (Lagrange.eval_nodal ..).symm
  have hb : AnalyticAt ℂ (eqn A) (0,d i) :=
    analytic_det (A:=fun p : E × ℂ => p.2 • (1:Matrix ι ι ℂ) - A p.1)
      ((analyticAt_snd.smul analyticAt_const).sub (ha.comp (f:=Prod.fst) analyticAt_fst))
  refine implicit_unique hb (by rw [hq]; exact Lagrange.eval_nodal_at_node (Finset.mem_univ i)) ?_
  have hder : HasDerivAt (fun z : ℂ => ((0:E),z)) (0,1) (d i) :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have he : fderiv ℂ (eqn A) (0,d i) (0,1) = Q.derivative.eval (d i) := by
    have h := hb.differentiableAt.hasFDerivAt.comp_hasDerivAt
      (f:=fun z : ℂ => ((0:E),z)) (d i) hder
    simp only [Function.comp_def,hq] at h
    exact h.unique (Q.hasDerivAt (d i))
  rw [he]
  unfold Q
  rw [Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ i)]
  exact Lagrange.eval_nodal_not_at_node fun j hj h =>
    (Finset.mem_erase.mp hj).1 (hd j h.symm)

end XXZ.Paper93B.HS.Line
end
