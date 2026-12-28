import AnnalsGibbs.ActionLocal
import XXZ.PhaseFourSiteStripFinite

/-! Periodic chains. At an exceptional spectral argument the identity
after multiplying by Q only gives 0 = 0. Recover the eigenvalue first
from a fixed nonzero component, then use continuity in the argument. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA
set_option maxHeartbeats 950000
variable {L M : ℕ}

theorem approach {I : Type} [Fintype I] (u : ℂ) (v : I → ℂ) :
    ∀ᶠ (r : ℝ) in 𝓝[≠] (0:ℝ), ∀ i, sinh (u + Complex.ofReal r - v i) ≠ 0 := by
  refine eventually_all.mpr fun i => ?_
  by_cases he : u.re = (v i).re
  · filter_upwards [self_mem_nhdsWithin] with r hr
    apply Step61.Site.Fusion.sinh_off
    simpa [he] using (show r ≠ 0 from hr)
  have hn : ContinuousAt (fun r : ℝ => u.re + r - (v i).re) 0 := by fun_prop
  filter_upwards [(hn.eventually_ne (y:=0) (by simpa using sub_ne_zero.mpr he)).filter_mono
    nhdsWithin_le_nhds] with r hr
  exact Step61.Site.Fusion.sinh_off (by simpa using hr)

theorem through_zeros {I J : Type} [Fintype I] [Fintype J]
    {w : J → ℂ} (hw : w ≠ 0) (v : I → ℂ) (F : ℂ → J → ℂ) (R : ℂ → ℂ)
    (hf : ∀ i, Continuous (fun u => F u i)) (hr : Continuous R)
    (h : ∀ u, (∀ i, sinh (u-v i) ≠ 0) → (∏ i, sinh (u-v i)) • F u = R u • w) :
    ∃ τ : ℂ → ℂ, (∀ u, F u = τ u • w) ∧ (∀ u, τ u * (∏ i, sinh (u-v i)) = R u) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
  change w j ≠ 0 at hj
  let τ := fun u => F u j / w j
  have hc : Continuous τ := (hf j).div_const _
  have hτ (u : ℂ) (hu : ∀ i, sinh (u-v i) ≠ 0) : τ u * (∏ i, sinh (u-v i)) = R u := by
    have hh := congrFun (h u hu) j
    simp only [Pi.smul_apply,smul_eq_mul] at hh
    unfold τ
    field_simp
    linear_combination hh
  have extend (f g : ℂ → ℂ) (hf : Continuous f) (hg : Continuous g)
      (e : ∀ u, (∀ i, sinh (u-v i) ≠ 0) → f u = g u) (u : ℂ) : f u = g u := by
    have ht : Tendsto (fun r : ℝ => u + r) (𝓝[≠] (0:ℝ)) (𝓝 u) := by
      have hh : Continuous (fun r : ℝ => u + r) := continuous_const.add continuous_ofReal
      simpa using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
    exact tendsto_nhds_unique_of_eventuallyEq ((hf.tendsto u).comp ht) ((hg.tendsto u).comp ht)
      ((approach u v).mono fun _ hv => e _ hv)
  refine ⟨τ,fun u => ?_,extend _ R (hc.mul (by fun_prop)) hr hτ⟩
  funext i
  apply extend _ (fun z => τ z * w i) (hf i) (hc.mul continuous_const) _ u
  intro z hz
  have hh := congrFun (h z hz) i
  simp only [Pi.smul_apply,smul_eq_mul,← hτ z hz] at hh
  apply mul_left_cancel₀ (show (∏ i, sinh (z-v i)) ≠ 0 from Finset.prod_ne_zero_iff.mpr
    fun i _ => hz i)
  exact hh.trans (by ring)

theorem transfer_cont (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ) (z : ℂ)
    (w : Sector L M → ℂ) (i : Sector L M) :
    Continuous fun u => (transfer M l η θ z u *ᵥ w) i := by
  simp only [mulVec,dotProduct]
  apply continuous_finsetSum
  intro j _
  rw [continuous_iff_continuousAt]
  intro u
  have h := (Block.ContinuousEntries.ends (L:=L) (x:=u) (a:=fun _ => 1) (d:=fun _ => 1)
    continuousAt_const continuousAt_const).row (η:=fun _ => η) continuousAt_const
    (w:=fun u j => u - θ j) (fun _ => continuousAt_id.sub continuousAt_const) l
  have hc : Continuous (fun A : Op L => A i.val j.val) := continuous_id.matrix_elem _ _
  have hc' := hc.continuousAt.comp (h.a.add ((continuousAt_const (y:=z)).smul h.d))
  exact hc'.mul continuousAt_const

#print axioms approach
#print axioms through_zeros
#print axioms transfer_cont
end XXZ.AnnalsGibbs.Q.Generic.ABA
end
