import GermNear

/-! Read off analytic left and right eigenvectors from the projection.
The spectral gap in a closed ball gives one exponential bound for all
powers, including the zeroth power. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original
open Filter Gibbs.Centered.Cluster
open scoped Topology ContDiff
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  {a : ℂ} {ℓ : E →L[ℂ] ℂ} {r : E}

theorem projected_vectors {A Q : E →L[ℂ] E} (ha : a ≠ 0) (h : Gap ⟨a⁻¹ • A,Q,ℓ,r⟩) :
    let v := Q r
    let ψ := (ℓ v)⁻¹ • (ℓ.comp Q)
    ψ v = 1 ∧ A v = a • v ∧ (∀ x, ψ (A x) = a * ψ x) ∧ ∀ x, Q x = ψ x • v := by
  have hn : ℓ (Q r) ≠ 0 := h.nonzero
  have hi : Q (Q r) = Q r := DFunLike.congr_fun h.idempotent r
  have hr : a⁻¹ • A (Q r) = Q r := DFunLike.congr_fun h.right r
  have hl (x : E) : Q (A x) = a • Q x := by
    have he : Q (a⁻¹ • A x) = Q x := DFunLike.congr_fun h.left x
    rw [map_smul] at he
    exact (inv_smul_eq_iff₀ ha).mp he
  refine ⟨?_, (inv_smul_eq_iff₀ ha).mp hr, fun x => ?_, fun x => ?_⟩
  · change (ℓ (Q r))⁻¹ * ℓ (Q (Q r)) = 1
    rw [hi, inv_mul_cancel₀ hn]
  · change (ℓ (Q r))⁻¹ * ℓ (Q (A x)) = a * ((ℓ (Q r))⁻¹ * ℓ (Q x))
    rw [hl, map_smul, smul_eq_mul, mul_left_comm]
  · have he : ℓ (Q r) • Q x = ℓ (Q x) • Q r := by
      obtain ⟨y,u,hu⟩ := h.rank
      change ∀ x, Q x = u x • y at hu
      simp only [hu, map_smul, smul_eq_mul, smul_smul]
      congr 1
      ring
    change Q x = ((ℓ (Q r))⁻¹ * ℓ (Q x)) • Q r
    rw [mul_smul, ← he, inv_smul_smul₀ hn]

namespace AnalyticBranch
variable {f : X → (E →L[ℂ] E)} {z : X} {t : X → ℂ} {P : X → (E →L[ℂ] E)}

/-- The normalization uses the fixed boundary vectors at the centre. -/
theorem vectors [CompleteSpace E] (h : AnalyticBranch f z a ℓ r t P) :
    ∃ (v : X → E) (ψ : X → E →L[ℂ] ℂ), AnalyticAt ℂ v z ∧ AnalyticAt ℂ ψ z ∧
      ∀ᶠ w in 𝓝 z, ψ w (v w) = 1 ∧ f w (v w) = t w • v w ∧
        (∀ x, ψ w (f w x) = t w * ψ w x) ∧ ∀ x, P w x = ψ w x • v w := by
  let v (w : X) := P w r
  let ψ (w : X) := (ℓ (v w))⁻¹ • (ℓ.comp (P w))
  have hv : AnalyticAt ℂ v z :=
    ((ContinuousLinearMap.apply ℂ E r).analyticAt _).comp h.projection
  have hn : ℓ (v z) ≠ 0 := h.near.self_of_nhds.2.nonzero
  have hc : ContDiffAt ℂ ω (fun w => ℓ.comp (P w)) z :=
    contDiffAt_const.clm_comp h.projection.contDiffAt
  have hψ : AnalyticAt ℂ ψ z := (((ℓ.analyticAt _).comp hv).inv hn).smul hc.analyticAt
  refine ⟨v,ψ,hv,hψ,?_⟩
  filter_upwards [h.near] with w hw
  exact projected_vectors hw.1 hw.2

theorem uniform_power [CompleteSpace E] [ProperSpace X] (h : AnalyticBranch f z a ℓ r t P)
    (hf : AnalyticAt ℂ f z) :
    ∃ ε C γ : ℝ, 0 < ε ∧ 0 < C ∧ 0 < γ ∧ ∀ w ∈ Metric.closedBall z ε, ∀ n : ℕ,
      ‖((t w)⁻¹ • f w)^n - P w‖ ≤ C * Real.exp (-γ*n) := by
  have hn : ℓ (P z r) ≠ 0 := h.near.self_of_nhds.2.nonzero
  let : Nontrivial E := ⟨⟨r,0,fun e => by simp [e] at hn⟩⟩
  have hev : ∀ᶠ w in 𝓝 z, ContinuousAt (fun x => (t x)⁻¹ • f x) w ∧
      ContinuousAt P w ∧ Gap ⟨(t w)⁻¹ • f w,P w,ℓ,r⟩ := by
    filter_upwards [h.near, h.root.eventually_analyticAt, h.projection.eventually_analyticAt,
      hf.eventually_analyticAt] with w hw ht hp hf'
    exact ⟨(ht.continuousAt.inv₀ hw.1).smul hf'.continuousAt, hp.continuousAt, hw.2⟩
  obtain ⟨ε,hε,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hev
  let K := Metric.closedBall z ε
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall z ε)
  let : Nonempty K := ⟨⟨z,Metric.mem_closedBall_self hε.le⟩⟩
  let V (w : K) : Transfer E := ⟨(t w)⁻¹ • f w,P w,ℓ,r⟩
  have hv : Family V := by
    refine ⟨?_,?_,continuous_const,continuous_const,fun w => (he w.property).2.2⟩
    · exact continuous_iff_continuousAt.mpr fun w =>
        (he w.property).1.comp continuous_subtype_val.continuousAt
    · exact continuous_iff_continuousAt.mpr fun w =>
        (he w.property).2.1.comp continuous_subtype_val.continuousAt
  obtain ⟨C,γ,hC,hγ,hv'⟩ := hv.approximation
  exact ⟨ε,C,γ,hε,hC,hγ,fun w hw => (hv' ⟨w,hw⟩).gap⟩

end AnalyticBranch
end XXZ.AnnalsGibbs.Original
