import StringsIX.OppIXGeneralSpin
import StringsIX.SelectResult
import AnnalsGibbs.OVIIIMatrix

/-! The full-spin action of the actual two fusions and their opposite
derivative. We use Selection.Fixed at a single length and never divide
by a transfer eigenvalue or by a Baxter polynomial. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.General
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Step61.Site.Fusion.Spin.MetricForm.Line
open Matrix Finset Complex Filter
open scoped Topology
set_option maxHeartbeats 600000
open AnnalsGibbs.Q.Generic AnnalsGibbs.Gibbs.Bond Selection WithLp

variable {per : Bool} {L N : ℕ} {t b g : ℝ} {u : ℂ}
  {V : Frame L N} {f : Values L N} {a : Coeff L N}

theorem spec_analytic (hu : u.re ≠ 0) {τ : ℂ → ℂ} (ht : ∀ z, AnalyticAt ℂ τ z)
    (per : Bool) (M L : ℕ) (t b g : ℝ) (i : ℕ) :
    AnalyticAt ℂ (fun v => spec per M L t b g τ v i) u := by
  cases per
  · exact (Ends.mk t b g).spec_analytic hu ht L i (M+1)
  exact Twisted.spec_analytic t b hu ht L i (M+1)

theorem value_analytic (hu : u.re ≠ 0) {τ : ℂ → ℂ} (ht : ∀ z, AnalyticAt ℂ τ z)
    (per : Bool) (M L : ℕ) (t b g : ℝ) :
    AnalyticAt ℂ (General.value per M L t b g u τ) 0 := by
  have hB := (spec_analytic hu ht per M L t b g 1).comp_of_eq (f:=fun z : ℂ => u+z/4)
    (x:=(0:ℂ)) (by fun_prop) (by simp)
  have hA := (spec_analytic hu ht per M L t b g 0).comp_of_eq (f:=fun z : ℂ => u-z/4)
    (x:=(0:ℂ)) (by fun_prop) (by simp)
  exact (hB.mul hA).div analyticAt_const (den_ne hu per M L t b g)

theorem fusion_action (hu : u.re ≠ 0) (hf : Fixed per L N t b g V f a)
    (M : ℕ) (i : Sector L N) (k : ℕ) :
    Inversion.Reorder.op (fusion per M L t b g u k) (liftVector (spinBasis V i)) =
      spec per M L t b g (f i) u k • liftVector (spinBasis V i) := by
  cases per
  · let e := Ends.mk t b g
    exact e.fused_eigen hu (hf.open_line i) k M (e.initial hu L k)
      (fun j _ => e.full_step hu L k j)
  exact Twisted.fused_eigen hu (hf.periodic_line i) k M

theorem spin_action_at {z : ℂ} (hp : (u+z/4).re ≠ 0) (hm : (u-z/4).re ≠ 0)
    (hf : Fixed per L N t b g V f a) (M : ℕ) (i : Sector L N) :
    spin per M L t b g u z *ᵥ (liftVector (spinBasis V i)).ofLp =
      General.value per M L t b g u (f i) z • (liftVector (spinBasis V i)).ofLp := by
  let y := (liftVector (spinBasis V i)).ofLp
  have hB : fusion per M L t b g (u+z/4) 1 *ᵥ y =
      spec per M L t b g (f i) (u+z/4) 1 • y := congrArg WithLp.ofLp (fusion_action hp hf M i 1)
  have hA : fusion per M L t b g (u-z/4) 0 *ᵥ y =
      spec per M L t b g (f i) (u-z/4) 0 • y := congrArg WithLp.ofLp (fusion_action hm hf M i 0)
  change spin per M L t b g u z *ᵥ y = General.value per M L t b g u (f i) z • y
  rw [spin,Matrix.smul_mulVec,←Matrix.mulVec_mulVec,hA,Matrix.mulVec_smul,hB,
    smul_smul,smul_smul,General.value]
  congr 1
  ring

theorem spin_action (hu : u.re ≠ 0) (hf : Fixed per L N t b g V f a)
    (M : ℕ) (i : Sector L N) :
    ∀ᶠ z in 𝓝 (0:ℂ), spin per M L t b g u z *ᵥ (liftVector (spinBasis V i)).ofLp =
      General.value per M L t b g u (f i) z • (liftVector (spinBasis V i)).ofLp := by
  have hp : ContinuousAt (fun z : ℂ => (u+z/4).re) 0 := by fun_prop
  have hm : ContinuousAt (fun z : ℂ => (u-z/4).re) 0 := by fun_prop
  filter_upwards [hp.eventually_ne (by simpa using hu),hm.eventually_ne (by simpa using hu)]
    with z h₁ h₂
  exact spin_action_at h₁ h₂ hf M i

theorem spin_zero (hu : u.re ≠ 0) (hf : Fixed per L N t b g V f a)
    (M : ℕ) (i : Sector L N) :
    spin per M L t b g u 0 *ᵥ (liftVector (spinBasis V i)).ofLp =
      product per M L t b g u (f i) • (liftVector (spinBasis V i)).ofLp := by
  rw [←value_zero]
  exact (spin_action hu hf M i).self_of_nhds

theorem spin_deriv (hn : sinh (I*t) ≠ 0) (hu : u.re ≠ 0)
    (hf : Fixed per L N t b g V f a) (M : ℕ) (i : Sector L N) :
    derivM (spin per M L t b g u) *ᵥ (liftVector (spinBasis V i)).ofLp =
      deriv (General.value per M L t b g u (f i)) 0 • (liftVector (spinBasis V i)).ofLp := by
  let v := (liftVector (spinBasis V i)).ofLp
  funext x
  have ha := HasDerivAt.fun_sum (u:=Finset.univ)
    (fun y _ => (spin_diff hn hu per M L b g x y).hasDerivAt.mul_const (v y))
  have hh := (value_analytic hu (hf.analytic i) per M L t b g).differentiableAt
  have hb := (hh.hasDerivAt.mul_const (v x)).congr_of_eventuallyEq
    (f₁:=fun z => (spin per M L t b g u z *ᵥ v) x)
      ((spin_action hu hf M i).mono fun z h => congrFun h x)
  exact ha.unique hb

theorem residual_action (hn : sinh (I*t) ≠ 0) (hu : u.re ≠ 0)
    (hf : Fixed per L N t b g V f a) (M : ℕ) (i : Sector L N) (d : ℂ) :
    residual per M L t b g u d *ᵥ (liftVector (spinBasis V i)).ofLp =
      (deriv (General.value per M L t b g u (f i)) 0 -
        mult per * (L:ℂ) * d * product per M L t b g u (f i)) •
      (liftVector (spinBasis V i)).ofLp := by
  rw [residual,Matrix.sub_mulVec,Matrix.smul_mulVec,spin_deriv hn hu hf,spin_zero hu hf,
    smul_smul,sub_smul]

#print axioms XXZ.StringsIX.Resonance.Opp.General.spec_analytic
#print axioms XXZ.StringsIX.Resonance.Opp.General.value_analytic
#print axioms XXZ.StringsIX.Resonance.Opp.General.fusion_action
#print axioms XXZ.StringsIX.Resonance.Opp.General.spin_action_at
#print axioms XXZ.StringsIX.Resonance.Opp.General.spin_action
#print axioms XXZ.StringsIX.Resonance.Opp.General.spin_zero
#print axioms XXZ.StringsIX.Resonance.Opp.General.spin_deriv
#print axioms XXZ.StringsIX.Resonance.Opp.General.residual_action
end XXZ.StringsIX.Resonance.Opp.General
end
