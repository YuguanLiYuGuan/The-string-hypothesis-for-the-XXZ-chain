import XXZ.PhaseThreeJacMap

/-! §3.1. Inversion with both the parameter and the target allowed to vary.
We use the augmented map from Step61.Chart.Jac.branch, keeping its full inverse.
Analyticity follows from OpenPartialHomeomorph.analyticAt_symm' in
Mathlib/Analysis/Calculus/FDeriv/Analytic.lean (mathlib4, Apache-2.0,
commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842). -/

noncomputable section
open Filter Module
open scoped Topology
namespace XXZ.Paper93B.Centre
open Step61.Chart

theorem joint_inverse {A F : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [FiniteDimensional ℂ A] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {f : ℂ × A → F} {α : ℂ} {x : A}
    (ha : AnalyticAt ℂ f (α,x)) (hd : Module.finrank ℂ A = Module.finrank ℂ F)
    (hi : ∀ v : A, HasDerivAt (fun z : ℂ => f (α,x + z • v)) 0 0 → v = 0) :
    ∃ g : ℂ × F → A, g (α,f (α,x)) = x ∧ AnalyticAt ℂ g (α,f (α,x)) ∧
      (∀ᶠ v in 𝓝 (α,f (α,x)), f (v.1,g v) = v.2) ∧
      ∀ᶠ v in 𝓝 ((α,f (α,x)),x), f (v.1.1,v.2) = v.1.2 → v.2 = g v.1 := by
  have hin := Jac.partial_inj ha hi
  let H (p : ℂ × A) := (p.1,f p)
  let D := (ContinuousLinearMap.fst ℂ ℂ A).prod (fderiv ℂ f (α,x))
  have hD : HasStrictFDerivAt H D (α,x) := hasStrictFDerivAt_fst.prodMk ha.hasStrictFDerivAt
  have hinj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    rintro ⟨u,v⟩ hv
    have hu : u = 0 := congrArg Prod.fst hv
    subst u
    have hw : Jac.partialMap f (α,x) v = 0 := congrArg Prod.snd hv
    rw [hin (hw.trans (map_zero _).symm)]
    rfl
  have he : finrank ℂ (ℂ × A) = finrank ℂ (ℂ × F) := by rw [finrank_prod,finrank_prod,hd]
  let i := (LinearEquiv.ofBijective D.toLinearMap
    ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hinj⟩).toContinuousLinearEquiv
  have hI : HasStrictFDerivAt H (i : (ℂ × A) →L[ℂ] (ℂ × F)) (α,x) := hD
  let u := hI.toOpenPartialHomeomorph H
  have hs : (α,x) ∈ u.source := hI.mem_toOpenPartialHomeomorph_source
  have hH : AnalyticAt ℂ H (α,x) := analyticAt_fst.prod ha
  have hi' : AnalyticAt ℂ (u.symm : ℂ × F → ℂ × A) (H (α,x)) :=
    u.analyticAt_symm' hs hH hI.hasFDerivAt.fderiv
  have hg : AnalyticAt ℂ (fun v => (u.symm v).2) (H (α,x)) := analyticAt_snd.comp hi'
  refine ⟨_,congrArg Prod.snd (u.left_inv hs),hg,?_,?_⟩
  · have ht : u.target ∈ 𝓝 (α,f (α,x)) := u.open_target.mem_nhds (u.map_source hs)
    filter_upwards [ht] with v hv
    have hv' : H (u.symm v) = v := u.right_inv hv
    have h₁ : (u.symm v).1 = v.1 := congrArg Prod.fst hv'
    calc f (v.1,(u.symm v).2) = f (u.symm v) := congrArg f (Prod.ext h₁.symm rfl)
         _ = v.2 := congrArg Prod.snd hv'
  · have hc : ContinuousAt (fun v : (ℂ × F) × A => (v.1.1,v.2)) ((α,f (α,x)),x) := by fun_prop
    filter_upwards [hc.preimage_mem_nhds (u.open_source.mem_nhds hs)] with v hv
    intro heq
    have he' : H (v.1.1,v.2) = v.1 := Prod.ext rfl heq
    have hu : u.symm (H (v.1.1,v.2)) = (v.1.1,v.2) := u.left_inv hv
    rw [he'] at hu
    exact (congrArg Prod.snd hu).symm

end XXZ.Paper93B.Centre
