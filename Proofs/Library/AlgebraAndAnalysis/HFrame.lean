import XXZ.Paper93BHCharacter
import XXZ.Paper93BHRExceptional
import XXZ.Paper93BHSJoint
/-! Appendix A.3. Recognize the analytic site response on the same
physical line, first off the resonance and then at its centre. -/
noncomputable section
open Polynomial Complex Matrix Filter Metric
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Paper93B.H
open Step33 Step34 Step37 Step37.FcWronskian Step60.Fusion Step60.Free.Reflection
  Step61.Orbit Step61.Chart Step61.Auxiliary Step61.Fixed.Comparison Step61.Site Step65.Det
  Step65.Station Step65.Orbits
variable {n m d : ℕ} {P : Formula n} {U : Mat n} {H : ℂ → Sq n ℂ}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}
    {c K : ℝ}
set_option maxHeartbeats 1600000

private theorem atCentre {E : Type} [TopologicalSpace E] {R : Type} [TopologicalSpace R]
    [T2Space R] [Mul R] [ContinuousMul R] (f g : ℂ × E → R) (z : ℂ) (e : E)
    (hf : ContinuousAt f (z,e)) (hg : ContinuousAt g (z,e))
    (hp : ∀ᶠ u in 𝓝[≠] z, Commute (f (u,e)) (g (u,e))) :
    Commute (f (z,e)) (g (z,e)) := by
  have ht : Tendsto (fun u => (u,e)) (𝓝[≠] z) (𝓝 (z,e)) :=
    (show ContinuousAt (fun u : ℂ => (u,e)) z by fun_prop).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique_of_eventuallyEq ((hf.tendsto.comp ht).mul (hg.tendsto.comp ht))
    ((hg.tendsto.comp ht).mul (hf.tendsto.comp ht)) (hp.mono fun _ h => h.eq)

theorem commutes_near (hr : UnscaledRead P) (hel : Defined P)
    (hm : 2 ≤ m) (hn : m ≤ n) (hd : d.Coprime m) (h0 : 0 < d) (h1 : d < m) :
    ∀ᶠ z in 𝓝 (angle d m), ∀ (θ : FcSite n) (j k : Index n),
      Commute (extended P m θ j z) (extended P m θ k z) := by
  have hp : ∀ᶠ z in 𝓝[≠] (angle d m), ∀ (θ : FcSite n) (j k : Index n),
      Commute (extended P m θ j z) (extended P m θ k z) := by
    filter_upwards [near_regular n (angle d m)] with z hz θ j k
    rw [on_regular (hel z hz θ),on_regular (hel z hz θ)]
    exact ((HR.recovered_commute (hel z hz θ) j k).smul_left _).smul_right _
  filter_upwards [eventually_nhdsWithin_iff.mp hp] with z hz θ j k
  by_cases he : z = angle d m
  · subst z
    let F := fun (i : Index n) (p : ℂ × FcSite n) => extended P m p.2 i p.1
    exact atCentre (F j) (F k) (angle d m) θ
      (HS.joint_scaled hr hel hm hn hd h0 h1 j θ).continuousAt
      (HS.joint_scaled hr hel hm hn hd h0 h1 k θ).continuousAt
      (hp.mono fun _ h => h θ j k)
  exact hz he θ j k

theorem at_resonance (h : Homogeneous n m d U H A B τ) (hr : UnscaledRead P)
    (hel : Defined P) (hm : 2 ≤ m) (hn : m ≤ n)
    (hd : d.Coprime m) (h0 : 0 < d) (h1 : d < m) (i : Word n)
    (hc : CurveData P c) (hc₀ : 0 < c)
    {χ : ℂ × FcSite n → Index n → ℂ} (hχ : AnalyticAt ℂ χ (angle d m,0))
    (hχ₀ : χ (angle d m,0) = data n (A i) (B i) (angle d m))
    (hl : ∀ᶠ p in 𝓝 (angle d m,(0:FcSite n)),
      IsLine (fun j => extended P m p.2 j p.1) (χ p)) :
    Estimate (fun θ j => extended P m θ j (angle d m))
      (data n (A i) (B i) (angle d m)) (c*‖sinh (angle d m)‖/2) := by
  let α := angle d m
  have hp : ContinuousAt (fun z : ℂ => (z,(0:FcSite n))) α := by fun_prop
  have hx := HR.exceptional_identify h hr hel hm hn hd h0 h1 i
    (χ:=fun z => χ (z,0)) (hχ.continuousAt.comp_of_eq hp rfl) hχ₀ (hp.eventually hl)
  intro k
  obtain ⟨_,ζ,_,θ,ha,hz,ht,_⟩ := fcDirections k
  obtain ⟨e,hv⟩ := h.variations hm hd i (Pi.single k 1)
  have hv' : siteDirection m d (A i) (B i) k e := hv
  let φ := fun p : ℂ × ℂ => (p.1,θ p.2)
  have hφ : AnalyticAt ℂ φ (α,0) := analyticAt_fst.prod (ha.comp_of_eq (show AnalyticAt ℂ (fun p : ℂ × ℂ => p.2) (α,0) from analyticAt_snd) rfl)
  have hφ₀ : φ (α,0) = (α,0) := by simp [φ,hz]
  let X := χ ∘ φ
  have hX : AnalyticAt ℂ X (α,0) := hχ.comp_of_eq hφ hφ₀
  have hX' : Tendsto φ (𝓝 (α,0)) (𝓝 (α,(0:FcSite n))) := by
    rw [←hφ₀];exact hφ.continuousAt
  have hX₀ : ∀ᶠ z in 𝓝 α, X (z,0) = data n (A i) (B i) z := by
    simpa only [X,φ,Function.comp_apply,hz] using hx
  have hh := specialize_curve h hr hel hm hd i k ht hX (hX'.eventually hl) hX₀ hv'
  have hs : Tendsto (fun t : ℂ => (α,t)) (𝓝 0) (𝓝 (α,0)) :=
    (show ContinuousAt (fun t : ℂ => (α,t)) 0 by fun_prop)
  have hl' : ∀ᶠ t in 𝓝 (0:ℂ), IsLine (fun j => extended P m (θ t) j α) (X (α,t)) :=
    hs.eventually (hX'.eventually hl)
  have hz' := hX₀.self_of_nhds
  refine ⟨e α,?_,fun j _ hK => at_exception h hr hel hm hn hd h0 h1 i hc hc₀ k j hK hv'⟩
  rw [←hz']
  exact realize ha.continuousAt hz ht rfl hl' hh

end XXZ.Paper93B.H

