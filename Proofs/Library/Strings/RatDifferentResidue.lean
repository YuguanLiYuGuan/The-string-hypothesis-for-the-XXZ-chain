import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The two shifts of the one-site logarithmic derivative have opposite
residues. We only need the limits of z times these functions. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
variable {d η : ℂ}

def Res (f : ℂ → ℂ) (c : ℂ) :=
  Tendsto (fun z => z * f z) (𝓝[≠] (0:ℂ)) (𝓝 c)

theorem Res.of_continuous (hf : ContinuousAt f 0) : Res f 0 := by
  have h := (continuousAt_id (x:=(0:ℂ))).tendsto.mul hf.tendsto
  simpa [Res] using h.mono_left (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ))

theorem Res.congr (hf : Res f c) (he : f =ᶠ[𝓝[≠] (0:ℂ)] g) : Res g c :=
  Tendsto.congr' (he.mono fun _ hz => congrArg (_ * ·) hz) hf

theorem Res.add (hf : Res f c) (hg : Res g d) : Res (fun z => f z + g z) (c+d) := by
  unfold Res at *
  simpa only [mul_add] using hf.add hg

theorem Res.sub (hf : Res f c) (hg : Res g d) : Res (fun z => f z - g z) (c-d) := by
  unfold Res at *
  simpa only [mul_sub] using hf.sub hg

theorem Res.const_mul (hf : Res f c) (a : ℂ) : Res (fun z => a * f z) (a*c) := by
  unfold Res at *
  exact (hf.const_mul a).congr fun z => by ring

theorem Res.div_const (hf : Res f c) (a : ℂ) : Res (fun z => f z / a) (c/a) := by
  unfold Res at *
  exact (hf.div_const a).congr fun z => by ring

theorem Res.not_analytic (hf : Res f c) (hc : c ≠ 0) (hg : AnalyticAt ℂ g 0) :
    ¬ (f =ᶠ[𝓝[≠] (0:ℂ)] g) := fun he =>
  hc (tendsto_nhds_unique (hf.congr he) (Res.of_continuous hg.continuousAt))

def site (φ : ℂ → ℂ) (η a y : ℂ) := a * (logDeriv φ (y+η) - logDeriv φ (y-η))

theorem site_residues {φ : ℂ → ℂ} (a : ℂ) (h₀ : AnalyticAt ℂ φ 0)
    (hz : φ 0 = 0) (hs : deriv φ 0 ≠ 0)
    (hp : AnalyticAt ℂ φ (2*η)) (hn : AnalyticAt ℂ φ (-(2*η)))
    (hp0 : φ (2*η) ≠ 0) (hn0 : φ (-(2*η)) ≠ 0) :
    Res (fun z => site φ η a (z+η)) (-a) ∧ Res (fun z => site φ η a (z-η)) a := by
  have h : Res (logDeriv φ) 1 := by
    simpa [Res] using h₀.tendsto_mul_logDeriv_simple_zero hz hs
  have hreg (c : ℂ) (hc : AnalyticAt ℂ φ c) (hnc : φ c ≠ 0) :
      Res (fun z => logDeriv φ (z+c)) 0 := by
    apply Res.of_continuous
    have hd : ContinuousAt (logDeriv φ) c := hc.deriv.continuousAt.div hc.continuousAt hnc
    exact ContinuousAt.comp (g:=logDeriv φ) (f:=fun z => z+c) (by simpa using hd)
      (continuousAt_id.add continuousAt_const)
  constructor
  · convert ((hreg _ hp hp0).sub h).const_mul a using 1
    · funext z
      rw [site,add_sub_cancel_right,show z+η+η = z+2*η by ring]
    ring
  convert (h.sub (hreg _ hn hn0)).const_mul a using 1
  · funext z
    rw [site,sub_add_cancel,show z-η-η = z+ -(2*η) by ring]
  ring

#print axioms XXZ.AnnalsGibbs.Distinct.Res.of_continuous
#print axioms XXZ.AnnalsGibbs.Distinct.Res.not_analytic
#print axioms XXZ.AnnalsGibbs.Distinct.site_residues
end XXZ.AnnalsGibbs.Distinct
end
