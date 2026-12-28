import StringsIX.OppHolomorphic

/-! Field continuity and joint continuity with the spectral parameter.
The norm bound in OppMajorant works for every free Gibbs state with the
same local spectral constants. The Schwarz estimate therefore yields a
modulus independent of the field. We use the scalar estimate from
Mathlib.Analysis.Complex.Schwarz (fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
Apache-2.0, Lean 4.36.0), as in LocalUniform. For comparison the general
compact-family result in bjbraams/lean-SCV, NormalFamily.lean
(8e67c93adb9342d922c06bf1fbe5301a98847c0e, Apache-2.0, Lean 4.36.0-rc1)
requires bounds on all compact subsets. No external theorem is assumed. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic Step61.Site.Fusion.Spin.MetricForm
open Matrix Finset Product Product.ScalarQuotient Model
open Gibbs Gibbs.Bond Gibbs.Centered
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 600000
variable {M n : ℕ} {η u : ℂ} {hp : Interior M η} {c : Model} {Δ z : ℝ}
open Step61.Site.Fusion.Spin.MetricForm.Line
open AnnalsGibbs.Inversion
open Complex (I)
variable {phaseBit : Bool} {b w t x y B K δ : ℝ} {v : ℂ}

/-- uniformBulk already quantifies over a neighbourhood of z. -/
theorem bulk_nearby (hu : uniformBulk b z Δ) : ∀ᶠ w in 𝓝 z, uniformBulk b w Δ := by
  obtain ⟨C,γ,hC,hg,h⟩ := hu
  exact h.eventually_nhds.mono fun _ hw => ⟨C,γ,hC,hg,hw⟩

theorem centre_field (hp : Interior (M+1) (anisotropy t)) (hu : uniformBulk b z Δ)
    (hv : v ∈ window (M+1) phaseBit t) :
    ContinuousAt (centre hp (parameter (M+1) phaseBit t v) b Δ) z := by
  obtain ⟨_,_,_,hc⟩ := strict_caps b z Δ hv.2 hv.1 hp
  have hg := window_scalar hv
  rw [parameter_eq] at hg ⊢
  exact (trace_centre hu hc hg).1

/-- One majorant on one spectral neighbourhood works simultaneously for
all real thermodynamic parameters and all volumes. -/
theorem field_majorant (hp : Interior (M+1) (anisotropy t))
    (hv : v ∈ window (M+1) phaseBit t) :
    ∃ D : ℝ, ∀ᶠ u in 𝓝 v, ∀ b w Δ : ℝ, ∀ n,
      ‖finiteMean hp b w Δ n (parameter (M+1) phaseBit t u)‖ ≤ D := by
  let U := window (M+1) phaseBit t
  obtain ⟨R,hR⟩ := local_pair (M:=M) (phaseBit:=phaseBit) (t:=t)
    (show Continuous (fun s : U => (s:ℂ).re) from Complex.continuous_re.comp continuous_subtype_val)
    (show Continuous (fun s : U => (s:ℂ).im) from Complex.continuous_im.comp continuous_subtype_val)
    (fun s => s.property.2) (fun s => s.property.1) ⟨v,hv⟩
  have hr := (eventually_nhds_subtype_iff U ⟨v,hv⟩ (fun a =>
    ∀ n i j, ‖normal (M+1) (anisotropy t) (point (M+1) phaseBit t a.re a.im) n i j‖ ≤ R)).mp hR
  change ∀ᶠ a in 𝓝[U] v, _ at hr
  rw [(window_open _ _ _).nhdsWithin_eq hv] at hr
  have hc : Continuous (parameter (M+1) phaseBit t) := by unfold parameter; fun_prop
  have hb := (boundOne_continuous (window_scalar hv) R).comp (x:=v) hc.continuousAt
  refine ⟨price hp (boundOne (M+1) (anisotropy t) (parameter (M+1) phaseBit t v) R + 1),?_⟩
  filter_upwards [hr,hb.eventually_lt_const (lt_add_one _)] with a ha hh b w Δ n
  exact finite_bound hp b w Δ (R:=R) (by rw [parameter_eq]; exact ha) hh.le n

theorem spectral_modulus (hp : Interior (M+1) (anisotropy t))
    (hv : v ∈ window (M+1) phaseBit t) :
    ∃ L : ℝ, ∀ᶠ a in 𝓝 v, ∀ b w Δ : ℝ,
      (∀ n, dist (finiteMean hp b w Δ n (parameter (M+1) phaseBit t a))
        (finiteMean hp b w Δ n (parameter (M+1) phaseBit t v)) ≤ L * dist a v) ∧
      (uniformBulk b w Δ →
        dist (centre hp (parameter (M+1) phaseBit t a) b Δ w)
          (centre hp (parameter (M+1) phaseBit t v) b Δ w) ≤ L * dist a v) := by
  obtain ⟨D,hD⟩ := field_majorant hp hv
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (inter_mem ((window_open _ _ _).mem_nhds hv) hD)
  have ha : Differentiable ℂ (parameter (M+1) phaseBit t) := by unfold parameter; fun_prop
  refine ⟨(D+D)/r,?_⟩
  filter_upwards [Metric.ball_mem_nhds v hr] with a hx b w Δ
  let F := fun n u => finiteMean hp b w Δ n (parameter (M+1) phaseBit t u)
  have hi (n : ℕ) : dist (F n a) (F n v) ≤ (D+D)/r * dist a v := by
    refine Complex.dist_le_div_mul_dist_of_mapsTo_ball (f:=F n) ?_ ?_ hx
    · intro p h₁
      exact ((finite_analytic hp (window_scalar (h h₁).1) b w Δ n).differentiableAt.comp p
        (ha p)).differentiableWithinAt
    intro p h₁
    rw [Metric.mem_closedBall]
    exact (dist_le_norm_add_norm _ _).trans
      (add_le_add ((h h₁).2 b w Δ n) ((h (Metric.mem_ball_self hr)).2 b w Δ n))
  refine ⟨hi,fun hu => ?_⟩
  have hl := (window_limit hp phaseBit hu).1
  exact le_of_tendsto ((hl.tendsto_at (h hx).1).dist (hl.tendsto_at hv))
    (Eventually.of_forall hi)

theorem window_centre_joint (hp : Interior (M+1) (anisotropy t))
    (hu : uniformBulk b z Δ) (hv : v ∈ window (M+1) phaseBit t) :
    ContinuousAt (fun q : ℂ × ℝ => centre hp (parameter (M+1) phaseBit t q.1) b Δ q.2)
      (v,z) := by
  obtain ⟨L,hL⟩ := spectral_modulus hp hv
  have h₁ : ContinuousAt (fun q : ℂ × ℝ => L * dist q.1 v) (v,z) := by fun_prop
  have h₂ := (centre_field hp hu hv).comp (x:=(v,z)) continuousAt_snd
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε he
  have ha : ∀ᶠ q : ℂ × ℝ in 𝓝 (v,z), L * dist q.1 v < ε/2 :=
    h₁.eventually (gt_mem_nhds (by simp; positivity))
  filter_upwards [ha,continuousAt_fst.eventually hL,continuousAt_snd.eventually (bulk_nearby hu),
    Metric.tendsto_nhds.mp h₂.tendsto (ε/2) (by positivity)] with q hq hq' hq'' hq'''
  refine (dist_triangle _ (centre hp (parameter (M+1) phaseBit t v) b Δ q.2) _).trans_lt ?_
  exact (add_lt_add (((hq' b q.2 Δ).2 hq'').trans_lt hq) hq''').trans_eq (add_halves ε)

theorem centre_joint (hp : Interior (M+1) (anisotropy t))
    (hu : uniformBulk b z Δ) (hv : v ∈ window (M+1) phaseBit t) :
    ContinuousAt (fun q : ℂ × ℝ => centre hp q.1 b Δ q.2)
      (parameter (M+1) phaseBit t v,z) := by
  let p := parameter (M+1) phaseBit t
  let g := fun q : ℂ × ℝ => (2 * (q.1 - p v) + v,q.2)
  have hg : Continuous g := by unfold g; fun_prop
  have he (q : ℂ × ℝ) : p (g q).1 = q.1 := by
    unfold g p parameter
    dsimp only
    ring
  have hi : g (p v,z) = (v,z) := by simp [g]
  have hc := window_centre_joint hp hu hv
  rw [← hi] at hc
  have hh := hc.comp (x:=(p v,z)) hg.continuousAt
  change ContinuousAt (fun q : ℂ × ℝ => centre hp (p (g q).1) b Δ q.2) (p v,z) at hh
  simpa only [he] using hh

theorem centre_strict_joint (hp : Interior (M+1) (anisotropy t))
    (hu : uniformBulk b z Δ) (ha : PassNorm.Admissible (M+1) phaseBit t y) (hx : x ≠ 0) :
    ContinuousAt (fun q : ℂ × ℝ => centre hp q.1 b Δ q.2)
      (point (M+1) phaseBit t x y,z) := by
  have h : (⟨x,y⟩ : ℂ) ∈ window (M+1) phaseBit t := ⟨hx,ha⟩
  simpa only [parameter_eq] using centre_joint hp hu h

#print axioms XXZ.StringsIX.Resonance.Opp.bulk_nearby
#print axioms XXZ.StringsIX.Resonance.Opp.centre_field
#print axioms XXZ.StringsIX.Resonance.Opp.field_majorant
#print axioms XXZ.StringsIX.Resonance.Opp.spectral_modulus
#print axioms XXZ.StringsIX.Resonance.Opp.window_centre_joint
#print axioms XXZ.StringsIX.Resonance.Opp.centre_joint
#print axioms XXZ.StringsIX.Resonance.Opp.centre_strict_joint
end XXZ.StringsIX.Resonance.Opp
end
