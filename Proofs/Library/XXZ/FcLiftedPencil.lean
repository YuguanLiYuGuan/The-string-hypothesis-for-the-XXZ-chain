/- Port of this project's lean/XXZ/RegularRootCover.lean and BetheLiftedComponent.lean to Lean 4.36. -/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic

open Filter Set Metric Function Polynomial
open scoped Topology Polynomial

noncomputable section
namespace XXZ

/-- The simple-root implicit function, with uniqueness on the joint zero
    set near the base pair. -/
theorem exists_analytic_implicit_simple_root {P : ℂ × ℂ → ℂ} {a b : ℂ}
    (ha : AnalyticAt ℂ P (a,b)) (he : P (a,b) = 0)
    (hn : fderiv ℂ P (a,b) (0,1) ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f a ∧ f a = b ∧
      (∀ᶠ z in 𝓝 a, P (z,f z) = 0) ∧
      (∀ᶠ p in 𝓝 (a,b), P p = 0 → f p.1 = p.2) := by
  let H (p : ℂ × ℂ) := (p.1,P p)
  let d := fderiv ℂ P (a,b)
  let D : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := (ContinuousLinearMap.fst ℂ ℂ ℂ).prod d
  have hD : HasStrictFDerivAt H D (a,b) := hasStrictFDerivAt_fst.prodMk ha.hasStrictFDerivAt
  have hinj : Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    rintro ⟨x,y⟩ hv
    have hx : x = 0 := congrArg Prod.fst hv
    subst x
    have hy : d (0,y) = 0 := congrArg Prod.snd hv
    have hf : (0,y) = y • ((0:ℂ),1) := by simp
    rw [hf,map_smul,smul_eq_mul,mul_eq_zero] at hy
    simp [hy.resolve_right hn]
  let i := (LinearEquiv.ofBijective D.toLinearMap
    ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  have hI : HasStrictFDerivAt H (i : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (a,b) := hD
  let u := hI.toOpenPartialHomeomorph H
  have hs : (a,b) ∈ u.source := hI.mem_toOpenPartialHomeomorph_source
  have hH : AnalyticAt ℂ H (a,b) := analyticAt_fst.prod ha
  have hi : AnalyticAt ℂ (u.symm : ℂ × ℂ → ℂ × ℂ) (H (a,b)) :=
    u.analyticAt_symm' hs hH hI.hasFDerivAt.fderiv
  have hh : H (a,b) = (a,0) := Prod.ext rfl he
  rw [hh] at hi
  let f := fun z : ℂ => (u.symm (z,0)).2
  have hpair : AnalyticAt ℂ (fun z : ℂ => (z,(0:ℂ))) a := analyticAt_id.prod analyticAt_const
  have hfirst : AnalyticAt ℂ f a := analyticAt_snd.comp (hi.comp (f := fun z : ℂ => (z,0)) hpair)
  have hbase := u.left_inv hs
  change u.symm (H (a,b)) = (a,b) at hbase
  rw [hh] at hbase
  refine ⟨f,hfirst,congrArg Prod.snd hbase,?_,?_⟩
  · have ht := u.open_target.mem_nhds (u.map_source hs)
    change u.target ∈ 𝓝 (H (a,b)) at ht
    rw [hh] at ht
    have hc : ContinuousAt (fun z : ℂ => (z,(0:ℂ))) a := by fun_prop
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
namespace Bethe
/-- A polynomial in the scalar parameter (the coefficient variable) and
in the site exponent (the outer variable), with endpoints F and G. -/
def liftedSitePencil (F G : ℂ[X]) : ℂ[X][X] :=
  F.map C + C X * (G-F).map C

theorem liftedSitePencil_eval (F G : ℂ[X]) (s : ℂ) :
    (liftedSitePencil F G).map (evalRingHom s) = F + C s * (G-F) := by
  have comp : (evalRingHom s).comp C = RingHom.id ℂ := by
    apply RingHom.ext
    intro c
    simp
  simp [liftedSitePencil, Polynomial.map_map,comp]

theorem liftedSitePencil_monic_degree {F G : ℂ[X]} (mf : F.Monic) (mg : G.Monic)
    (de : G.natDegree = F.natDegree) :
    (liftedSitePencil F G).Monic ∧ (liftedSitePencil F G).natDegree=F.natDegree := by
  have dg : G.degree=F.degree := by
    rw [degree_eq_natDegree mg.ne_zero,degree_eq_natDegree mf.ne_zero,de]
  have less : (G-F).degree < F.degree := dg ▸ degree_sub_lt_left dg mg.ne_zero (mg.trans mf.symm)
  have main : (C (X : ℂ[X]) * (G-F).map C).degree < (F.map C).degree := by
    rw [degree_map_eq_of_injective C_injective,degree_C_mul X_ne_zero]
    exact degree_map_le.trans_lt less
  exact ⟨(mf.map _).add_of_left main, (natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt main)).trans
    (mf.natDegree_map _)⟩

end Bethe
end XXZ
