import XXZ.PhaseThreeChartInverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! Step 61 §§5.3–6. Holomorphic inversion with a moving shift parameter.
The proof follows the open partial homeomorphism construction used for
the scalar case in FcLiftedPencil and PhaseThreeFreeMotion. -/
noncomputable section
open Filter Module
open scoped Topology
namespace XXZ.Step61.Chart.Jac
variable {A F : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {f : ℂ × A → F} {α : ℂ} {x : A}

def partialMap (f : ℂ × A → F) (p : ℂ × A) : A →L[ℂ] F :=
  fderiv ℂ f p ∘L ContinuousLinearMap.inr ℂ ℂ A

theorem partial_has (ha : AnalyticAt ℂ f (α,x)) :
    HasFDerivAt (fun t => f (α,t)) (partialMap f (α,x)) x := by
  have h : HasFDerivAt (fun t : A => (α,t)) (ContinuousLinearMap.inr ℂ ℂ A) x :=
    (hasFDerivAt_const α x).prodMk (hasFDerivAt_id _)
  exact ha.differentiableAt.hasFDerivAt.comp (f:=fun t : A => (α,t)) _ h

theorem partial_inj (ha : AnalyticAt ℂ f (α,x))
    (hi : ∀ v : A, HasDerivAt (fun z : ℂ => f (α,x + z • v)) 0 0 → v=0) :
    Function.Injective (partialMap f (α,x)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have h : HasDerivAt (fun z : ℂ => x + z • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add x
  apply hi
  have h' := (partial_has ha).comp_hasDerivAt_of_eq (0:ℂ) h (by simp)
  rw [hv] at h'
  exact h'

theorem branch (ha : AnalyticAt ℂ f (α,x))
    (hd : finrank ℂ A = finrank ℂ F)
    (hi : Function.Injective (partialMap f (α,x))) :
    ∃ t : ℂ → A, AnalyticAt ℂ t α ∧ t α = x ∧
      (∀ᶠ z in 𝓝 α, f (z,t z) = f (α,x)) := by
  let H (p : ℂ × A) := (p.1,f p)
  let D := (ContinuousLinearMap.fst ℂ ℂ A).prod (fderiv ℂ f (α,x))
  have hD : HasStrictFDerivAt H D (α,x) := hasStrictFDerivAt_fst.prodMk ha.hasStrictFDerivAt
  have hinj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    rintro ⟨u,v⟩ hv
    have hu : u = 0 := congrArg Prod.fst hv
    subst u
    have hw : partialMap f (α,x) v = 0 := congrArg Prod.snd hv
    rw [hi (hw.trans (map_zero _).symm)]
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
  let l (z : ℂ) := (z,f (α,x))
  have hl : AnalyticAt ℂ l α := analyticAt_id.prod analyticAt_const
  have hf : AnalyticAt ℂ (fun z => (u.symm (l z)).2) α :=
    analyticAt_snd.comp (hi'.comp (f:=l) (x:=α) hl)
  refine ⟨_,hf,congrArg Prod.snd (u.left_inv hs),?_⟩
  have ht : u.target ∈ 𝓝 (l α) := u.open_target.mem_nhds (u.map_source hs)
  filter_upwards [hl.continuousAt.preimage_mem_nhds ht] with z hz
  have h := u.right_inv hz
  change H (u.symm (l z)) = l z at h
  have h₁ : (u.symm (l z)).1 = z := congrArg Prod.fst h
  calc f (z,(u.symm (l z)).2) = f (u.symm (l z)) :=
          congrArg f (Prod.ext h₁.symm rfl)
       _ = f (α,x) := congrArg Prod.snd h

end XXZ.Step61.Chart.Jac

