import XXZ.PhaseFourSpecialAffine
import XXZ.PhaseFourSpecialCount

/-! Equality in the direct specialization persists under a sufficiently
small *common* change of the site target, keeping η fixed. -/
noncomputable section
open Polynomial Complex Filter Module
open scoped Topology
namespace XXZ.Step61.Specialize
open Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary Nearby Site
variable {n m d k : ℕ}


private theorem germ {p : Limit.Point n}
    (hr : Function.Injective (fderiv ℂ (siteMap n m k d) p))
    (hc : siteMap n m k d p = 0)
    {f g : Limit.Point n → Limit.Point n}
    (hf : Tendsto f (𝓝 0) (𝓝 p)) (hg : Tendsto g (𝓝 0) (𝓝 p))
    (he : ∀ᶠ y in 𝓝 (0:Limit.Point n), siteMap n m k d (f y)=y)
    (he' : ∀ᶠ y in 𝓝 (0:Limit.Point n), siteMap n m k d (g y)=y) :
    f =ᶠ[𝓝 0] g := by
  have hb : AnalyticAt ℂ (siteMap n m k d) p := Family.mv_map analyticAt_id _
  let F : ℂ × Limit.Point n → Limit.Point n := fun v => siteMap n m k d v.2
  have ha : AnalyticAt ℂ F (0,p) := hb.comp (x:=((0:ℂ),p)) analyticAt_snd
  have hi : ∀ v, HasDerivAt (fun z : ℂ => F (0,p+z • v)) 0 0 → v = 0 := by
    intro v hv
    have hu := hb.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℂ)
      (line_has_deriv p v) (by simp)
    exact hr ((hu.unique hv).trans (map_zero _).symm)
  obtain ⟨_,_,_,_,hu⟩ := invert_branch ha rfl hi
  rw [show F (0,p)=0 from hc] at hu
  have ht : Tendsto (fun y : Limit.Point n => ((0:ℂ),y)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [(ht.prodMk_nhds hf).eventually hu,(ht.prodMk_nhds hg).eventually hu,
    he,he'] with y hf' hg' hy hy' using (hf' hy).trans (hg' hy').symm

structure Solution (m d : ℕ) (R : ℂ[X]) (k : ℕ)
    (f : Limit.Point n → Limit.Point n) : Prop where
  bound : k*m ≤ n
  deg : R.natDegree = n-k*m
  residual : Glue.core m k (f 0) = R
  continuous : ContinuousAt f 0
  exactAt : ∀ᶠ y in 𝓝 (0:Limit.Point n), siteMap n m k d (f y)=y
  regular : Function.Injective (fderiv ℂ (siteMap n m k d) (f 0))

theorem Solution.stable {l : ℕ} {R S : ℂ[X]} {f g : Limit.Point n → Limit.Point n}
    (hf : Solution m d R k f) (hg : Solution m d S l g) (hm : 0 < m) :
    ∀ᶠ y in 𝓝 0, ((k,f y)=(l,g y) ↔ R=S) := by
  by_cases e : k=l
  · subst l
    by_cases h : R = S
    · have h₀ : f 0 = g 0 := unique_aux hf.regular
        (hf.residual.trans (h.trans hg.residual.symm))
        (hf.exactAt.self_of_nhds.trans hg.exactAt.self_of_nhds.symm)
      have hh := germ hf.regular hf.exactAt.self_of_nhds hf.continuous.tendsto
        (h₀.symm ▸ hg.continuous.tendsto : Tendsto g (𝓝 0) (𝓝 (f 0))) hf.exactAt hg.exactAt
      filter_upwards [hh] with y hy using ⟨fun _ => h,fun _ => by rw [hy]⟩
    have h₀ : f 0 ≠ g 0 := fun e => h (hf.residual.symm.trans
      ((congrArg (Glue.core m k) e).trans hg.residual))
    filter_upwards [(hf.continuous.tendsto.sub hg.continuous.tendsto).eventually_ne
      (sub_ne_zero.mpr h₀)] with y hy
    exact ⟨fun he => (hy (sub_eq_zero.mpr (Prod.mk.inj he).2)).elim,fun he => (h he).elim⟩
  refine Eventually.of_forall fun y => ⟨fun he => (e (Prod.mk.inj he).1).elim,fun he => ?_⟩
  have hh := hf.deg.symm.trans ((congrArg natDegree he).trans hg.deg)
  have hk := hf.bound
  have hl := hg.bound
  exact (e (Nat.eq_of_mul_eq_mul_right hm (show k*m=l*m by omega))).elim

end XXZ.Step61.Specialize

