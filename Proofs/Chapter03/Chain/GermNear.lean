import GermProject

/-! The argument in StringsIX/CompactIXNear.lean of the pinned S8 sources
is used here with analytic dependence of the scalar root and projector.
The boundary data in the gap condition remain fixed at the centre. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
open Filter
open scoped Topology ContDiff
set_option maxHeartbeats 620000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {F : Transfer E}

theorem Perron.analytic_nearby [CompleteSpace E] [Nontrivial E] (h : Perron F) :
    ∃ (t : (E →L[ℂ] E) → ℂ) (P : (E →L[ℂ] E) → (E →L[ℂ] E)),
      t F.T = 1 ∧ P F.T = F.P ∧ AnalyticAt ℂ t F.T ∧ AnalyticAt ℂ P F.T ∧
      ∀ᶠ A in 𝓝 F.T, t A ≠ 0 ∧ Gap {F with T := (t A)⁻¹ • A, P := P A} := by
  obtain ⟨t,ht,hc,he⟩ := h.analytic_eigenvalue
  let M (A : E →L[ℂ] E) := germModified F A (t A)
  let R (A : E →L[ℂ] E) := germModifiedInv F A (t A)
  let P (A : E →L[ℂ] E) := h.germProjection (R A)
  have hn : t F.T ≠ 0 := by rw [ht]; exact one_ne_zero
  have hm : AnalyticAt ℂ M F.T :=
    ((hc.smul analyticAt_const).sub analyticAt_id).add analyticAt_const
  have hi : IsUnit (M F.T) := by simpa [M,germModified,ht] using projection_unit h.gap
  have hr : AnalyticAt ℂ R F.T := by
    have hh : AnalyticAt ℂ Ring.inverse (M F.T) := by
      obtain ⟨u,hu⟩ := hi
      rw [←hu]
      exact analyticAt_inverse u
    exact hh.comp hm
  let d A := h.u (R A (R A h.v))
  have hd : AnalyticAt ℂ d F.T :=
    (h.u.analyticAt _).comp (((ContinuousLinearMap.apply ℂ E h.v).analyticAt _).comp
      (hr.mul hr))
  have hd0 : d F.T ≠ 0 := by
    unfold d R
    rw [ht,h.germModified_center.2.2.1]
    exact one_ne_zero
  have hp : AnalyticAt ℂ P F.T :=
    (hd.inv hd0).smul ((hr.mul analyticAt_const).mul hr)
  have hp0 : P F.T = F.P := by
    unfold P R
    rw [ht]
    exact h.germModified_center.2.2.2
  have ha : ContinuousAt (fun A => F.left (P A F.right)) F.T :=
    F.left.continuous.continuousAt.comp (hp.continuousAt.clm_apply continuousAt_const)
  have ha0 : F.left (P F.T F.right) ≠ 0 := by rw [hp0]; exact h.amplitude_ne
  have hs : Tendsto (fun A => (t A)⁻¹ • A - P A) (𝓝 F.T) (𝓝 (F.T-F.P)) := by
    have hh : ContinuousAt (fun A => (t A)⁻¹ • A - P A) F.T :=
      ((hc.continuousAt.inv₀ hn).smul continuousAt_id).sub hp.continuousAt
    simpa only [ht,hp0,inv_one,one_smul] using hh.tendsto
  refine ⟨t,P,ht,hp0,hc,hp,?_⟩
  filter_upwards [he,hc.continuousAt.eventually_ne hn,
    hm.continuousAt.eventually (Units.isOpen.eventually_mem hi),
    hd.continuousAt.eventually_ne hd0,ha.eventually_ne ha0,hs.eventually h.gap.germ_spectrum_near]
    with A ha ht' hunit hd' ha' hs'
  exact ⟨ht',h.germ_gap hunit ht' ha.2 hd' ha' hs'⟩

end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster

namespace XXZ.AnnalsGibbs.Original
open Filter Gibbs.Centered.Cluster
open scoped Topology ContDiff

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The normalized transfer has a rank-one projection with eigenvalue one.
The remaining spectrum is strictly inside the unit circle. -/
structure AnalyticBranch (f : X → (E →L[ℂ] E)) (z : X) (a : ℂ)
    (ℓ : E →L[ℂ] ℂ) (r : E) (t : X → ℂ) (P : X → (E →L[ℂ] E)) : Prop where
  center : t z = a
  root : AnalyticAt ℂ t z
  projection : AnalyticAt ℂ P z
  near : ∀ᶠ w in 𝓝 z, t w ≠ 0 ∧ Gap ⟨(t w)⁻¹ • f w, P w, ℓ, r⟩

theorem analytic_branch [CompleteSpace E] {F : Transfer E} (h : Perron F)
    {f : X → (E →L[ℂ] E)} {z : X} {a : ℂ} (ha : a ≠ 0)
    (hf : AnalyticAt ℂ f z) (hc : a⁻¹ • f z = F.T) :
    ∃ t P, AnalyticBranch f z a F.left F.right t P ∧ P z = F.P := by
  let : Nontrivial E := ⟨⟨h.v,0,fun e => by simpa [e] using h.normalized⟩⟩
  obtain ⟨s,Q,hs,hQ,hs',hQ',hn⟩ := h.analytic_nearby
  let A (w : X) := a⁻¹ • f w
  have hA : AnalyticAt ℂ A z := (analyticAt_const (v := a⁻¹)).smul hf
  have he : A z = F.T := hc
  rw [← he] at hs hQ hs' hQ' hn
  refine ⟨fun w => a * s (A w),fun w => Q (A w),⟨?_,(analyticAt_const (v := a)).mul (hs'.comp hA),
    hQ'.comp hA,?_⟩,hQ⟩
  · simp [hs]
  · filter_upwards [hA.continuousAt.eventually hn] with w hw
    refine ⟨mul_ne_zero ha hw.1,?_⟩
    rw [mul_inv_rev, ← smul_smul]
    exact hw.2

end XXZ.AnnalsGibbs.Original
