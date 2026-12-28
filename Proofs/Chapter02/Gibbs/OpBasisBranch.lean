import AnnalsGibbs.OpBasisPhysical

/-! Along one real parameter we need analyticity of the two ratios
and of the eigenvalues. The joint vectors can vary arbitrarily. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Open
variable {L N : ℕ} {l : List (Fin L)}
  {a g h : ℝ → ℝ} {s : ℝ}

theorem ratio_analytic (ha : AnalyticAt ℝ a s) (hg : AnalyticAt ℝ g s)
    (hn : sinh (I * (a s : ℂ)) ≠ 0) :
    AnalyticAt ℝ (fun x => ratio (a x) (g x)) s := by
  have hη : AnalyticAt ℝ (fun x => I * (a x : ℂ)) s :=
    analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp ha)
  exact (analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp hg)).neg.div
    (analyticAt_sinh.restrictScalars.comp hη) hn

set_option maxHeartbeats 1200000 in
theorem branch_open (hl : l.Nodup) (hall : ∀ j, j ∈ l) {τ : ℝ → ℂ → ℂ}
    (ha : AnalyticAt ℝ a s) (hg : AnalyticAt ℝ g s) (hh : AnalyticAt ℝ h s)
    (hn : sinh (I * (a s : ℂ)) ≠ 0)
    (hloc : ∀ᶠ x in 𝓝 s, ∃ w : Sector L N → ℂ, w ≠ 0 ∧
      ∀ u, transfer N l (I * (a x:ℂ)) 0 (ratio (a x) (g x)) (ratio (a x) (h x)) u *ᵥ w =
        τ x u • w)
    (hev : ∀ᶠ x in 𝓝 s, ∀ u, AnalyticAt ℝ (fun z => τ z u) x) :
    ∃ (j : Fin (N+1)) (c : ℝ → Fin (N+1) → ℂ), ∀ᶠ x in 𝓝 s,
      AnalyticAt ℝ c x ∧ c x j = 1 ∧
      (Q.openEnds L N sinh cosh (τ x) (I * (a x:ℂ)) (g x) (h x)).RealSolution (c x) := by
  let y : ℝ → Parameters L :=
    fun x => (I * (a x:ℂ),0,ratio (a x) (g x),ratio (a x) (h x))
  let f : ℝ → ℂ → ℂ := fun x u => t (I * (a x:ℂ)) u * τ x u
  have hη : AnalyticAt ℝ (fun x => I * (a x : ℂ)) s :=
    analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp ha)
  have hy : AnalyticAt ℝ y s :=
    hη.prod (analyticAt_const.prod ((ratio_analytic ha hg hn).prod (ratio_analytic ha hh hn)))
  have hf : ∀ᶠ x in 𝓝 s, ∀ u, AnalyticAt ℝ (fun z => f z u) x := by
    filter_upwards [hev,hη.eventually_analyticAt] with x hx he u
    exact (analyticAt_sinh.restrictScalars.comp (analyticAt_const.add he)).mul (hx u)
  have H := analytic_TQ_of_creation (actualData N hl hall) (U := Set.univ) (p := y) (f := f)
    isPreconnected_univ univ_mem (fun p _ => parameters_analytic N p) (fun p _ => matrix_analytic l p)
    (hloc.mono fun x ⟨w,hw,hv⟩ => ⟨Set.mem_univ _,w,hw,cleared_action hv⟩) hy hf
    (Eventually.of_forall fun x => ⟨1,scalar_data L N (a x) (g x) (h x),
      cleared_adjoint hl N (a x) (g x) (h x)⟩)
  simpa only [y,f,homogeneous] using H

#print axioms ratio_analytic
#print axioms branch_open
end XXZ.AnnalsGibbs.Q.Generic.ABA.Open
end
