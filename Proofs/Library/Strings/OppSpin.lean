import StringsIX.NodeShiftIXPhysical
import StringsIX.NodeShiftIXPair

/-! Opposite shifts in eq:split, with fixed denominator. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Filter Matrix Finset Product Selection Bond
open scoped Topology
set_option maxHeartbeats 1600000
variable (c : Model)


open AnnalsGibbs.Q.Generic WithLp
variable {V : c.Basis} {f : c.Eigenvalues} {a : c.Polys}

def oppositeSpin (z : ℂ) : c.Full :=
  (c.nodeDen 0)⁻¹ • (c.fullFusion c.t (z/2) 1 (c.s-1) *
    c.fullFusion c.t (-z/2) 0 (c.s-1))

theorem oppositeSpin_action (hf : Fixed c.per c.L c.N c.t c.b c.d V f a)
    (i : c.Site) :
    ∀ᶠ z in 𝓝 (0:ℂ), c.oppositeSpin z *ᵥ (liftVector (spinBasis V i)).ofLp =
      c.oppositeP (f i) z • (liftVector (spinBasis V i)).ofLp := by
  have h₁ : Tendsto (fun z : ℂ => z/2) (𝓝 0) (𝓝 0) :=
    by simpa only [zero_div] using (show ContinuousAt (fun z : ℂ => z/2) 0 by fun_prop).tendsto
  have h₂ : Tendsto (fun z : ℂ => -z/2) (𝓝 0) (𝓝 0) := by
    simpa only [neg_div,neg_zero] using h₁.neg
  filter_upwards [h₁.eventually c.x_ne,h₂.eventually c.x_ne] with z hz hz'
  let y := (liftVector (spinBasis V i)).ofLp
  have hs : c.s-1+1 = c.s := by have := c.hs; omega
  have hB : c.fullFusion c.t (z/2) 1 (c.s-1) *ᵥ y =
      c.spec c.t (f i) (z/2) 1 c.s • y := by
    have h := c.fullFusion_action hf hz 1 (c.s-1) i
    rw [hs] at h
    exact congrArg WithLp.ofLp h
  have hA : c.fullFusion c.t (-z/2) 0 (c.s-1) *ᵥ y =
      c.spec c.t (f i) (-z/2) 0 c.s • y := by
    have h := c.fullFusion_action hf hz' 0 (c.s-1) i
    rw [hs] at h
    exact congrArg WithLp.ofLp h
  change c.oppositeSpin z *ᵥ y = c.oppositeP (f i) z • y
  rw [oppositeSpin,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,hA,Matrix.mulVec_smul,
    hB,smul_smul,smul_smul,oppositeP]
  congr 1
  ring

theorem oppositeSpin_deriv (hf : Fixed c.per c.L c.N c.t c.b c.d V f a)
    (hd : ∀ x y, DifferentiableAt ℂ (fun z => c.oppositeSpin z x y) 0)
    (i : c.Site) :
    derivM c.oppositeSpin *ᵥ (liftVector (spinBasis V i)).ofLp =
      deriv (c.oppositeP (f i)) 0 • (liftVector (spinBasis V i)).ofLp := by
  let v := (liftVector (spinBasis V i)).ofLp
  funext x
  have ha := HasDerivAt.fun_sum (u:=Finset.univ)
    (fun y _ => (hd x y).hasDerivAt.mul_const (v y))
  have hb := (((c.analytic_oppositeP hf i).differentiableAt.hasDerivAt).mul_const
    (v x)).congr_of_eventuallyEq (f₁:=fun z => (c.oppositeSpin z *ᵥ v) x)
      ((c.oppositeSpin_action hf i).mono fun z h => congrFun h x)
  exact ha.unique hb

#print axioms oppositeSpin_action
#print axioms oppositeSpin_deriv
end XXZ.StringsIX.Resonance.Model
end
