import StringsIX.ProbIXGibbs
import StringsIX.SelectGibbsLimits

/-! The comparison in each application is the normalized finite sum on
the same joint eigenbasis used to define the physical Gibbs weights.
All other countable tests are left to the comparison in Section 5. -/
noncomputable section
namespace XXZ.StringsIX.ProbIX
open Set Filter MeasureTheory
open scoped Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 250000

open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Inversion XXZ.AnnalsGibbs.Inversion.Reorder.Fusion
open XXZ.AnnalsGibbs.Q.Generic
open Matrix XXZ.AnnalsGibbs.Gibbs XXZ.AnnalsGibbs.Gibbs.Bond

variable {m : ℕ → ℕ}

def sinOpen (e : SineEnds) (τ : Ends.Values m) (q : ∀ n, Coeff n (m n))
    (M : ℕ) (y : Sample m) :=
  sumError e.t (trigEquation e τ) q M (fun n ζ => e.edge n (e.start M ζ)) y.1 y.2

def ratOpen (e : RatEnds) (τ : Ends.Values m) (q : ∀ n, Coeff n (m n))
    (M : ℕ) (y : Sample m) :=
  sumError 1 (openEquation e τ) q M
    (fun n ζ => e.edge n (Twisted.Linear.start M ζ)) y.1 y.2

def ratTwist (φ : ℝ) (τ : Ends.Values m) (q : ∀ n, Coeff n (m n))
    (M : ℕ) (y : Sample m) :=
  sumError 1 (twistEquation φ τ) q M
    (fun n ζ => Twisted.Linear.edge φ n (Twisted.Linear.start M ζ)) y.1 y.2

def sinTwist (α φ : ℝ) (τ : Ends.Values m) (q : ∀ n, Coeff n (m n))
    (M : ℕ) (y : Sample m) :=
  sumError α (sine α φ τ) q M
    (fun n ζ => Twisted.Trig.edge α φ n (Twisted.start M α ζ)) y.1 y.2

variable (hm : ∀ n, m n ≤ n) {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (hc : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 c))
    (J h β : ℝ) (hJ : J ≠ 0)

include hm hc₀ hc₁ hc hJ

theorem sine_open (e : SineEnds) (hp : 0 < e.t) :
    ∃ (B : Ends.Bases m) (τ : Ends.Values m) (q : ∀ n, Coeff n (m n))
      (μ : Measures m) (w : Prob.Weights (Lines m)) (hr : RootMass μ),
      e.SineLines B τ ∧ TrigData e τ q μ ∧
      (∀ᵐ ζ ∂volume, ζ ∈ e.domain → ∀ n i M, TrigSums e B τ q n i M ζ) ∧
      (∀ᶠ n in atTop, ∀ i,
        hamiltonian J h (J*e.plus) (J*e.minus) (Real.cosh e.t) 0 false n *ᵥ (liftVector (B n i)).ofLp =
          (e.trueEnergy J h B n i : ℂ) • (liftVector (B n i)).ofLp) ∧
      w.p = e.probabilityH J h β B ∧
      Comparison w e.domain (sinOpen e τ q) ∧
      Convergence w hr e.domain (sinOpen e τ q) c
        (projectedKernel unwind) (differential unwind) := by
  obtain ⟨B,τ,q,μ,hB,_,hd,hs,hp'⟩ := sine_open_result e hp m
  obtain ⟨ha,ht⟩ := hp' J h β hJ
  have hb := ht hm (interior_of_limit hc₀ hc₁ hc)
  let w := weights hm (fun n i => -β * e.trueEnergy J h B n i)
  have hw : w.p = e.probabilityH J h β B := rfl
  have hcmp : Comparison w e.domain (sinOpen e τ q) := by
    constructor
    · apply open_of_bounds
      intro T hk hv
      obtain ⟨V,ho,h₁,h₂,_⟩ := hb 0 T hk hv
      exact ⟨V,ho,h₁,h₂⟩
    intro M T hk hv
    obtain ⟨V,_,hT,_,_,γ,hγ⟩ := hb M T hk hv
    rw [← hw] at hγ
    exact ⟨γ,of_estimates (w:=w) hγ (hd.1.regular e.t volume) hk hT⟩
  have hr := mass_of_family hd.1
  exact ⟨B,τ,q,μ,w,hr,hB,hd,hs volume,ha,hw,hcmp,
    convergence hr hc hcmp sine_formula sine_regular⟩

theorem rational_open (e : RatEnds) :
    ∃ (B : Ends.Bases m) (τ : Ends.Values m) (q : ∀ n, Coeff n (m n))
      (μ : Measures m) (w : Prob.Weights (Lines m)) (hr : RootMass μ),
      e.AllLevels B τ ∧ OpenData e τ q μ ∧
      (∀ᵐ ζ ∂volume, ζ ∈ Twisted.Linear.domain → ∀ n i M, OpenSums e B τ q n i M ζ) ∧
      (∀ᶠ n in atTop, ∀ i,
        hamiltonian J h (J*e.plus) (J*e.minus) 1 0 false n *ᵥ (liftVector (B n i)).ofLp =
          (e.trueEnergy J h B n i : ℂ) • (liftVector (B n i)).ofLp) ∧
      w.p = e.probabilityH J h β B ∧
      Comparison w Twisted.Linear.domain (ratOpen e τ q) ∧
      Convergence w hr Twisted.Linear.domain (ratOpen e τ q) c
        planeKernel planeDifferential := by
  obtain ⟨B,τ,q,μ,hB,hd,hs,hp'⟩ := rational_open_result e m
  obtain ⟨ha,ht⟩ := hp' J h β hJ
  have hb := ht hm (interior_of_limit hc₀ hc₁ hc)
  let w := weights hm (fun n i => -β * e.trueEnergy J h B n i)
  have hw : w.p = e.probabilityH J h β B := rfl
  have hcmp : Comparison w Twisted.Linear.domain (ratOpen e τ q) := by
    constructor
    · apply open_of_bounds
      intro T hk hv
      obtain ⟨V,ho,h₁,h₂,_⟩ := hb 0 T hk hv
      exact ⟨V,ho,h₁,h₂⟩
    intro M T hk hv
    obtain ⟨V,_,hT,_,_,γ,hγ⟩ := hb M T hk hv
    rw [← hw] at hγ
    exact ⟨γ,of_estimates (w:=w) hγ (hd.1.regular 1 volume) hk hT⟩
  have hr := mass_of_family hd.1
  exact ⟨B,τ,q,μ,w,hr,hB,hd,hs volume,ha,hw,hcmp,
    convergence hr hc hcmp plane_formula rational_regular⟩

theorem rational_periodic (φ : ℝ) :
    ∃ (B : Ends.Bases m) (τ : Ends.Values m) (q : ∀ n, Coeff n (m n))
      (μ : Measures m) (w : Prob.Weights (Lines m)) (hr : RootMass μ),
      Twisted.Linear.Lines φ B τ ∧ TwistData φ τ q μ ∧
      (∀ᵐ ζ ∂volume, ζ ∈ Twisted.Linear.domain → ∀ n i M, TwistSums φ B τ q n i M ζ) ∧
      (∀ᶠ n in atTop, ∀ i,
        hamiltonian J h 0 0 1 φ true n *ᵥ (liftVector (B n i)).ofLp =
          (Twisted.physicalEnergy 0 φ J h B n i : ℂ) • (liftVector (B n i)).ofLp) ∧
      w.p = Twisted.probabilityH 0 φ J h β B ∧
      Comparison w Twisted.Linear.domain (ratTwist φ τ q) ∧
      Convergence w hr Twisted.Linear.domain (ratTwist φ τ q) c
        planeKernel planeDifferential := by
  obtain ⟨B,τ,q,μ,hB,hd,_,hs,hp'⟩ := rational_periodic_result φ m
  obtain ⟨ha,ht⟩ := hp' J h β hJ
  have hb := ht hm (interior_of_limit hc₀ hc₁ hc)
  let w := weights hm (fun n i => -β * Twisted.physicalEnergy 0 φ J h B n i)
  have hw : w.p = Twisted.probabilityH 0 φ J h β B := rfl
  have hcmp : Comparison w Twisted.Linear.domain (ratTwist φ τ q) := by
    constructor
    · apply open_of_bounds
      intro T hk hv
      obtain ⟨V,ho,h₁,h₂,_⟩ := hb 0 T hk hv
      exact ⟨V,ho,h₁,h₂⟩
    intro M T hk hv
    obtain ⟨V,_,hT,_,_,γ,hγ⟩ := hb M T hk hv
    rw [← hw] at hγ
    exact ⟨γ,of_estimates (w:=w) hγ (hd.1.regular 1 volume) hk hT⟩
  have hr := mass_of_family hd.1
  exact ⟨B,τ,q,μ,w,hr,hB,hd,hs volume,ha,hw,hcmp,
    convergence hr hc hcmp plane_formula rational_regular⟩

theorem sine_periodic (α φ : ℝ) (hp : 0 < α) :
    ∃ (B : Ends.Bases m) (τ : Ends.Values m) (q : ∀ n, Coeff n (m n))
      (μ : Measures m) (w : Prob.Weights (Lines m)) (hr : RootMass μ),
      Twisted.Trig.Realization α φ B τ ∧ SineLines α φ τ q ∧ SineMeasures α φ τ q μ ∧
      (∀ᵐ ζ ∂volume, ζ ∈ Twisted.Trig.domain α → ∀ n i M,
        Twisted.Trig.P α φ n (M+2) (τ n i) (Twisted.start M α ζ) =
          1 + sinTwist α φ τ q M ⟨n,i⟩ ζ) ∧
      (∀ n, 2 ≤ n → ∀ i,
        hamiltonian J h 0 0 (Real.cosh α) φ true n *ᵥ (liftVector (B n i)).ofLp =
          (Twisted.Trig.physicalEnergy α φ J h B n i : ℂ) • (liftVector (B n i)).ofLp) ∧
      w.p = Twisted.Trig.probabilityH α φ J h β B ∧
      Comparison w (Twisted.Trig.domain α) (sinTwist α φ τ q) ∧
      Convergence w hr (Twisted.Trig.domain α) (sinTwist α φ τ q) c
        (projectedKernel unwind) (differential unwind) := by
  obtain ⟨B,τ,q,μ,hB,hq,hd,_,hp'⟩ :=
    joint_sine_result hp φ m hm (interior_of_limit hc₀ hc₁ hc)
  obtain ⟨ha,hb⟩ := hp' J h β hJ
  let w := weights hm (fun n i => -β * Twisted.Trig.physicalEnergy α φ J h B n i)
  have hw : w.p = Twisted.Trig.probabilityH α φ J h β B := rfl
  have hs : ∀ᵐ ζ ∂volume, ζ ∈ Twisted.Trig.domain α → ∀ n i M,
      Twisted.Trig.P α φ n (M+2) (τ n i) (Twisted.start M α ζ) =
        1 + sinTwist α φ τ q M ⟨n,i⟩ ζ := by
    filter_upwards [hq.ae_sums hB volume] with ζ hz hv n i M
    simpa only [sinTwist,sumError,values,add_comm (1:ℂ),sub_add_cancel] using (hz hv.1 n i M).2.1
  have hcmp : Comparison w (Twisted.Trig.domain α) (sinTwist α φ τ q) := by
    refine ⟨Twisted.Trig.domain_open _,?_⟩
    intro M T hk hv
    obtain ⟨V,_,hT,_,_,γ,hγ⟩ := hb M T hk hv
    rw [← hw] at hγ
    obtain ⟨hpos,h'⟩ := of_control (w:=w) hγ hk hT
    refine ⟨γ,hpos,?_⟩
    filter_upwards [h'] with y hy
    filter_upwards [hy,hs] with x hx h hxT
    have he := hx hxT
    rw [h (hv hxT) y.1 y.2 M,add_sub_cancel_left] at he
    exact he
  have hr := mass_of_sine hd
  exact ⟨B,τ,q,μ,w,hr,hB,hq,hd,hs,ha,hw,hcmp,
    convergence hr hc hcmp sine_formula sine_regular⟩

#print axioms XXZ.StringsIX.ProbIX.sine_open
#print axioms XXZ.StringsIX.ProbIX.rational_open
#print axioms XXZ.StringsIX.ProbIX.rational_periodic
#print axioms XXZ.StringsIX.ProbIX.sine_periodic
end XXZ.StringsIX.ProbIX
end
