import StringsIX.HighestIXProj

/-! Identification with the actual unperturbed eigenpair by the
implicit function theorem, without any assumption on the Bethe roots. -/
noncomputable section
namespace XXZ.StringsIX.Highest
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset Singlet Resonance.Model QtmClose
open scoped Topology
set_option maxHeartbeats 750000
variable {n : ℕ} (c : Resonance.Model)

open scoped ContDiff
open LocalLine

theorem identify {W : Q.Weights} (hn : W.s W.η ≠ 0) (z : ℝ)
    (f g : Variables n → Singlet.State n → ℂ)
    (hf : Tendsto f (𝓝 0) (𝓝 Singlet.amplitude))
    (hg : Tendsto g (𝓝 0) (𝓝 Singlet.amplitude))
    (ef : ∀ᶠ b in 𝓝 0, equation (basic W z n 0) (canonical n) (b,f b) = 0)
    (eg : ∀ᶠ b in 𝓝 0, equation (basic W z n 0) (canonical n) (b,g b) = 0) :
    f =ᶠ[𝓝 0] g := by
  let F := equation (basic W z n 0) (canonical n)
  let p : Variables n × (Singlet.State n → ℂ) := (0,Singlet.amplitude)
  have ha : AnalyticAt ℂ F p :=
    LocalLine.analytic (basic_analytic W z n 0 Singlet.amplitude) (canonical n)
  have hi := LocalLine.invertible (basic_affine W z n 0) ha
    (rank_one W z n) (nonzero hn z n)
  have hd : ContDiffAt ℂ ω F p := ha.contDiffAt
  have h : (ω : ℕ∞ω) ≠ 0 := by simp
  have he := hd.eventually_apply_eq_iff_implicitFunction h hi
  have h0 : F p = 0 := sub_eq_zero.mpr (rank_one W z n Singlet.amplitude)
  filter_upwards [ef,eg,(tendsto_id.prodMk_nhds hf).eventually he,
    (tendsto_id.prodMk_nhds hg).eventually he] with b he₁ he₂ hf' hg'
  exact (hf'.mp (he₁.trans h0.symm)).symm.trans (hg'.mp (he₂.trans h0.symm))

variable {c} {z : ℝ}
theorem Branch.agree (v : Branch c z n) :
    v.top =ᶠ[𝓝 0] (thermal (shift_physical c) (shift_nonzero c) z n).w := by
  let A := thermal (shift_physical c) (shift_nonzero c) z n
  obtain ⟨hx,hv,hh⟩ := thermal_spec (shift_physical c) (shift_nonzero c) z n
  apply identify (shift_nonzero c) z
  · rw [← v.top_init]
    exact v.top_analytic.continuousAt
  · rw [← hv]
    exact (analyticAt_pi_iff.mpr A.analytic).continuousAt
  · filter_upwards [v.project] with b hb
    change basic (weights c) z n 0 b (v.top b) -
      basic (weights c) z n 0 b (v.top b) (canonical n) • v.top b = 0
    rw [hb.2,Pi.smul_apply,hb.1,smul_eq_mul,mul_one,sub_self]
  · rw [hx] at hh
    filter_upwards [hh] with b hb
    exact sub_eq_zero.mpr hb.eigen

theorem Branch.thermal_value (v : Branch c z n) :
    ∀ᶠ b in 𝓝 0, normPair c n * v.value (0,b) =
      (thermal (shift_physical c) (shift_nonzero c) z n).q 2 0 b := by
  let A := thermal (shift_physical c) (shift_nonzero c) z n
  obtain ⟨hx,_,_⟩ := thermal_spec (shift_physical c) (shift_nonzero c) z n
  filter_upwards [v.agree,v.project] with b hb he
  change normPair c n * v.value (0,b) = basic (weights c) z n 0 b (A.w b) A.x
  change A.x = _ at hx
  change v.top b = A.w b at hb
  rw [hx,← hb,he.2, Pi.smul_apply,he.1,smul_eq_mul,mul_one]

#print axioms identify
#print axioms Branch.agree
#print axioms Branch.thermal_value
end XXZ.StringsIX.Highest
end
