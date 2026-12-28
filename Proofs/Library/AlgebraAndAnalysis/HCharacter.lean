import XXZ.Paper93BHPoint
import XXZ.Paper93BHSpecialize
/-! Appendix A.3. Recognize the analytic site response on the same
physical line, first off the resonance and then at its centre. -/
noncomputable section
open Polynomial Complex Matrix Filter Metric
open scoped Topology
namespace XXZ.Paper93B.H
open Step33 Step34 Step37 Step37.FcWronskian Step60.Fusion Step60.Free.Reflection
  Step61.Orbit Step61.Chart Step61.Auxiliary Step61.Fixed.Comparison Step61.Site Step65.Det
  Step65.Station Step65.Orbits
variable {n m d : ℕ} {P : Formula n} {U : Mat n} {H : ℂ → Sq n ℂ}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}
    {c K : ℝ}
set_option maxHeartbeats 1600000

theorem specialize_curve (h : Homogeneous n m d U H A B τ) (hr : UnscaledRead P)
    (hel : Defined P) (hm : 2 ≤ m) (hd : d.Coprime m) (i : Word n) (k : Index n)
    {θ : ℂ → FcSite n} (ht : ∀ t, fcSiteCoordinates n (θ t) = Pi.single k (-(t^fcDirectionDegree k)))
    {X : ℂ × ℂ → Index n → ℂ} (ha : AnalyticAt ℂ X (angle d m,0))
    (hl : ∀ᶠ p in 𝓝 (angle d m,(0:ℂ)),
      IsLine (fun j => extended P m (θ p.2) j p.1) (X p))
    (hx : ∀ᶠ z in 𝓝 (angle d m), X (z,0) = data n (A i) (B i) z)
    {e : ℂ → Values n 0} (he : siteDirection m d (A i) (B i) k e) :
    Tendsto (fun t : ℂ => (-(t^fcDirectionDegree k))⁻¹ • (X (angle d m,t) - X (angle d m,0)))
      (𝓝[≠] 0) (𝓝 (e (angle d m))) := by
  let α := angle d m
  have hh : ∀ᶠ z in 𝓝 α, ∀ᶠ t in 𝓝 (0:ℂ),
      IsLine (fun j => extended P m (θ t) j z) (X (z,t)) := by
    rw [nhds_prod_eq] at hl
    exact hl.curry
  have hu : ∀ᶠ z in 𝓝 α, AnalyticAt ℂ X (z,(0:ℂ)) :=
    (show ContinuousAt (fun z : ℂ => (z,(0:ℂ))) α by fun_prop).eventually ha.eventually_analyticAt
  have hf : ∃ᶠ z in 𝓝 α, Tendsto
      (fun t : ℂ => (-(t^fcDirectionDegree k))⁻¹ • (X (z,t) - X (z,0)))
      (𝓝[≠] 0) (𝓝 (e z)) := by
    refine Filter.Frequently.filter_mono ?_ (nhdsWithin_le_nhds (s:={α}ᶜ))
    apply ((axis_limit (angle_re d m)).and_eventually
      (((hh.and (hx.and hu)).filter_mono nhdsWithin_le_nhds).and ((near_regular n _).and
        ((Jac.delta_event hm hd).and ((recover_point h hr hm hd i).and he.2))))).mono
    rintro z ⟨hi,⟨hl',hx',ha'⟩,hp,hδ,⟨hne,hact⟩,hJ⟩
    let u := unscaled n (δ m z)⁻¹ (data n (A i) (B i) z)
    let y := unscaled n (δ m z)⁻¹ (e z)
    have hder : fderiv ℂ (mapCoeff n (cosh z)) u y = Pi.single k 1 := by
      have hm' := (Jac.partial_has (analytic_original n z u)).fderiv
      change fderiv ℂ (original n z) u = _ at hm'
      rw [Step61.Site.original_eq n hp.sinh_ne] at hm'
      rw [hm']
      exact hJ
    let f := fun t : ℂ => unscaled n (δ m z)⁻¹ (X (z,t))
    have hc : ContinuousAt f 0 := (unscaled_cont _).continuousAt.comp
      (ha'.continuousAt.comp_of_eq (show ContinuousAt (fun t : ℂ => (z,t)) 0 by fun_prop) rfl)
    have h₀ : f 0 = u := by unfold f u;rw [hx']
    have hb : ∀ᶠ t in 𝓝 (0:ℂ), IsLine (recovered P (z,θ t)) (f t) := by
      filter_upwards [hl'] with t hl''
      simp only [on_regular (hel z hp (θ t)),scaled] at hl''
      exact IsLine.cancel hδ.2 hl''
    have ht' := along_curve hr hel hp hi hne hact k hder hc h₀ ht hb
    have ht'' := ((unscaled_cont (δ m z)).tendsto y).comp ht'
    unfold y at ht''
    rw [restored hδ.2] at ht''
    refine ht''.congr' (Eventually.of_forall fun t => ?_)
    simp only [Function.comp_apply,map_smul,map_sub,f,restored hδ.2,hx']
  rw [tendsto_pi_nhds]
  intro j
  let F := fun p : ℂ × ℂ => X p j - X (p.1,0) j
  have hj : AnalyticAt ℂ (fun p => X p j) (α,0) := analyticAt_pi_iff.mp ha j
  have hF : AnalyticAt ℂ F (α,0) := hj.sub
    (hj.comp_of_eq (show AnalyticAt ℂ (fun p : ℂ × ℂ => (p.1,(0:ℂ))) (α,0) from analyticAt_fst.prod analyticAt_const) rfl)
  exact specialize (b:=fun z => e z j) (d:=fcDirectionDegree k) hF (sub_self _)
    ((continuous_apply j).continuousAt.comp he.1.continuousAt)
    (hf.mono fun z hz => tendsto_pi_nhds.mp hz j)

end XXZ.Paper93B.H

