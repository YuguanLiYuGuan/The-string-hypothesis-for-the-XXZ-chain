import AFReduced
import Bridge.StepsAxisCol

/- annals_final 4.4. Work on a single displacement neighbourhood for all
   D and all spectral points including the edge of the strip. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Distinct.ColumnTrace
open AxisPair ExtraAxis
open Column (el GD dh dl RP BP LamV resid ChainData FusionData Elim onCirc phiR_diff phiR_im phiT_diff phiT_im)
open Raw (phiR phiT)
set_option linter.ambiguousOpen false
set_option maxHeartbeats 1300000
variable {n : ℕ} {z : ℝ} {k : Fin n → ℕ} {c : Fin n → ℝ} {T Tr : ℕ → (Fin n → ℂ) → ℂ → ℂ}

theorem reduced_line (h : ColLine z k c T Tr) : ∃ U ∈ 𝓝 0, JointReduced U Tr := by
  cases h with
  | thermal =>
    obtain ⟨V,hV,hj⟩ := fusion_thermal_joint Physical.linear Complex.I_ne_zero z n
    exact ⟨V,hV.nhds,hj⟩
  | pair hk hx A =>
    obtain ⟨V,hV,hj⟩ := fusion_extra_line_joint hk (by simpa using hx) A
    rw [(extra_real A).2] at hj
    exact ⟨V,hV.nhds,hj⟩

theorem reduced_circle {Δ : ℝ} {hΔ : 1 < Δ} (h : ColCirc hΔ z k c T Tr) :
    ∃ U ∈ 𝓝 0, JointReduced U Tr := by
  cases h with
  | thermal =>
    obtain ⟨V,hV,hj⟩ := fusion_thermal_joint (Physical.sin (Real.arcosh Δ)) (trig_ne (Real.arcosh_pos hΔ)) z n
    exact ⟨V,hV.nhds,hj⟩
  | pair hk hx A =>
    obtain ⟨V,hV,hj⟩ := fusion_extra_circle_joint (Real.arcosh_pos hΔ) hk (by simpa using hx) A
    rw [(extra_real A).2] at hj
    exact ⟨V,hV.nhds,hj⟩

def LogStrip (t : ℝ) (Tr : ℕ → (Fin n → ℂ) → ℂ → ℂ) : Prop :=
  ∃ U ∈ 𝓝 (0 : Fin n → ℂ), ∀ D, 1 ≤ D → ∀ y : ℂ, |y.im| ≤ t → ∀ lam ∈ U,
    Tr D lam y ≠ 0 ∧ AnalyticAt ℂ (fun p : (Fin n → ℂ) × ℂ => GD Tr D p.1 p.2) (lam,y) ∧
      ‖GD Tr D lam y‖ ≤ 3/4

theorem log_strip {t : ℝ} {ϕ : ℂ → ℂ} {U : Set (Fin n → ℂ)}
    (F : FusionData ϕ t z k c U T Tr) (hd : Differentiable ℂ ϕ) (hz : ∀ x : ℂ, x.im ≠ 0 → ϕ x ≠ 0)
    (ht : 0 < t) (hj : ∃ V ∈ 𝓝 0, JointReduced V Tr) : LogStrip t Tr := by
  obtain ⟨V,hV,hj⟩ := hj
  refine ⟨U ∩ V,inter_mem F.nhds hV, fun D hD y hy lam hl => ?_⟩
  have ha := hj D hD (lam,y) ⟨hl.2,mem_univ _⟩
  have hb := hj D hD (0,y) ⟨mem_of_mem_nhds hV,mem_univ _⟩
  have he : AnalyticAt ℂ (fun p : (Fin n → ℂ) × ℂ => Tr D 0 p.2) (lam,y) :=
    hb.comp (f := fun p : (Fin n → ℂ) × ℂ => (0,p.2)) (x := (lam,y))
      (analyticAt_const.prod analyticAt_snd)
  have hn := F.Tr_ne hd hz ht hD hy
  refine ⟨?_,(ha.div he hn).clog ((F.ratio hl.1 hD hy).slit (by norm_num)),F.GD_le hl.1 hD hy⟩
  rw [F.Tr_exp hd hz ht hl.1 hD hy]
  exact mul_ne_zero hn (Complex.exp_ne_zero _)

theorem log_strip_line (h : ColLine z k c T Tr) : LogStrip 1 Tr := by
  obtain ⟨ρ,H⟩ := chain_isotropic h
  obtain ⟨U,-,F,-⟩ := Column.fusionData_isotropic one_pos H
  exact log_strip F phiR_diff phiR_im one_pos (reduced_line h)

theorem log_strip_circle {Δ : ℝ} {hΔ : 1 < Δ} (h : ColCirc hΔ z k c T Tr) :
    LogStrip (Real.arcosh Δ) Tr := by
  have ht := Real.arcosh_pos hΔ
  obtain ⟨⟨ρ,H⟩,hp⟩ := chain_easyAxis h
  obtain ⟨U,-,F,-⟩ := Column.fusionData_easyAxis ht H fun lam _ D _ y => hp lam D y
  exact log_strip F phiT_diff phiT_im ht (reduced_circle h)

#print axioms log_strip_line
#print axioms log_strip_circle
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
