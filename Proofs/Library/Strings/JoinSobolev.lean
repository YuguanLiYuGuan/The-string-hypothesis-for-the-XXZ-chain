import StringsIX.JoinWeak
import StringsIX.JoinResult

/-! Local W¹ᵖ convergence stated using the integration-by-parts definition
of the weak derivatives. All directions and all observation disks use the
same weakly convergent sequence of source measures. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint
open Complex Matrix Filter WithLp MeasureTheory
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1650000

variable {K : ℂ → Point → ℝ} {H : ℂ → ℂ → Point → ℝ}
  {μ : ℕ → Measure Point} {ν : FiniteMeasure (OnePoint ℂ)}

/-- Taking v = 1 and v = I gives the two real coordinate derivatives.
Membership and convergence are on every closed disk, separately for
the function and its weak derivative. -/
def SobolevLimit (K : ℂ → Point → ℝ) (H : ℂ → ℂ → Point → ℝ)
    (μ : ℕ → Measure Point) (ν : FiniteMeasure (OnePoint ℂ)) : Prop :=
  ∀ (v : ℂ) (p : ℝ≥0∞), 1 ≤ p → p < 2 → ∀ (R : ℝ) (u : ℕ → ℂ) (a : ℂ),
    Tendsto u atTop (𝓝 a) →
    let V := fun w => limitPotential ν K (w+a)
    let G := fun w => limitPotential ν (H v) (w+a)
    let Vn := fun n w => ∫ z, K (w+u n) z ∂μ n
    let Gn := fun n w => ∫ z, H v (w+u n) z ∂μ n
    (WeakDerivative v V G ∧ MemLp V p (window R) ∧ MemLp G p (window R)) ∧
    (∀ n, WeakDerivative v (Vn n) (Gn n) ∧
      MemLp (Vn n) p (window R) ∧ MemLp (Gn n) p (window R)) ∧
    Tendsto (fun n => eLpNorm (Vn n - V) p (window R)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (Gn n - G) p (window R)) atTop (𝓝 0)

theorem sobolev_of_weak (hm : ∀ n, IsFiniteMeasure (μ n))
    (hw : Tendsto (fun n => onSphere (μ n) (hm n)) atTop (𝓝 ν))
    (hd : ∀ v, WeakPotential K (H v) v)
    (hk : JointlyMeasurable K) (hj : ∀ v, JointlyMeasurable (H v))
    (hc : ∀ p : ℝ≥0∞, ∀ [Fact (1 ≤ p)], p < 2 → ContinuousKernel p K)
    (hh : ∀ v, ∀ p : ℝ≥0∞, ∀ [Fact (1 ≤ p)], p < 2 → ContinuousKernel p (H v)) :
    SobolevLimit K H μ ν := by
  intro v p hp hq R u a hu
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hl := hd v ν a
  have hn n := (hd v).finite (μ n) (hm n) (u n)
  exact ⟨⟨hl.1,hl.2 p hp hq R⟩,fun n => ⟨(hn n).1,(hn n).2 p hp hq R⟩,
    (hc p hq).limit hk hm hw hu R,(hh v p hq).limit (hj v) hm hw hu R⟩

theorem rational_sobolev (hm : ∀ n, IsFiniteMeasure (μ n))
    (hw : Tendsto (fun n => onSphere (μ n) (hm n)) atTop (𝓝 ν)) :
    SobolevLimit planeKernel planeDifferential μ ν :=
  sobolev_of_weak hm hw plane_weak plane_measurable planeDifferential_measurable
    (fun _ _ h => rational_lp h) (fun v _ _ h => rational_differential h v)

theorem sine_sobolev (hm : ∀ n, IsFiniteMeasure (μ n))
    (hw : Tendsto (fun n => onSphere (μ n) (hm n)) atTop (𝓝 ν)) :
    SobolevLimit (projectedKernel unwind) (differential unwind) μ ν :=
  sobolev_of_weak hm hw sine_weak sine_measurable
    (differential_measurable (by unfold unwind; fun_prop))
    (fun _ _ h => sine_lp h) (fun v _ _ h => sine_differential h v)

theorem hyperbolic_sobolev (hm : ∀ n, IsFiniteMeasure (μ n))
    (hw : Tendsto (fun n => onSphere (μ n) (hm n)) atTop (𝓝 ν)) :
    SobolevLimit (projectedKernel id) (differential id) μ ν :=
  sobolev_of_weak hm hw hyperbolic_weak hyperbolic_measurable
    (differential_measurable continuous_id)
    (fun _ _ h => hyperbolic_lp h) (fun v _ _ h => hyperbolic_differential h v)

variable {m : ℕ → ℕ} {q : ∀ n, Coeff n (m n)} {ρ : Measures m}
  {τ : Ends.Values m} {φ : ℝ}

def Subsequences (K : ℂ → Point → ℝ) (H : ℂ → ℂ → Point → ℝ) (ρ : Measures m) : Prop :=
  ∀ (L : ℕ → ℕ), (∀ j, 0 < L j) → ∀ (i : ∀ j, Sector (L j) (m (L j))) (c : ℝ),
    Tendsto (fun j => (m (L j):ℝ) / L j) atTop (𝓝 c) →
    ∃ (ν : FiniteMeasure (OnePoint ℂ)) (σ : ℕ → ℕ), StrictMono σ ∧
      (ν : Measure (OnePoint ℂ)).real Set.univ = c ∧
      (∃ hm : ∀ j, IsFiniteMeasure (ρ (L (σ j)) (i (σ j))),
        Tendsto (fun j => onSphere (ρ (L (σ j)) (i (σ j))) (hm j)) atTop (𝓝 ν)) ∧
      LocalLimits K (fun j => ρ (L (σ j)) (i (σ j))) ν ∧
      (∀ v, DerivativeLimit K (H v) v (fun j => ρ (L (σ j)) (i (σ j))) ν) ∧
      SobolevLimit K H (fun j => ρ (L (σ j)) (i (σ j))) ν

theorem Limits.sobolev (h : Limits K H ρ)
    (hs : ∀ {μ : ℕ → Measure Point} {ν : FiniteMeasure (OnePoint ℂ)}
      (hm : ∀ n, IsFiniteMeasure (μ n)),
      Tendsto (fun n => onSphere (μ n) (hm n)) atTop (𝓝 ν) → SobolevLimit K H μ ν) :
    Subsequences K H ρ := by
  intro L hL i c hc
  obtain ⟨ν,σ,hσ,hν,⟨hm,hw⟩,hl,hd⟩ := h L hL i c hc
  exact ⟨ν,σ,hσ,hν,⟨hm,hw⟩,hl,hd,hs hm hw⟩

theorem TrigData.subsequences {e : SineEnds} (h : TrigData e τ q ρ) :
    Subsequences (projectedKernel unwind) (differential unwind) ρ :=
  h.2.2.sobolev sine_sobolev

theorem OpenData.subsequences {e : RatEnds} (h : OpenData e τ q ρ) :
    Subsequences planeKernel planeDifferential ρ :=
  h.2.2.sobolev rational_sobolev

theorem TwistData.subsequences (h : TwistData φ τ q ρ) :
    Subsequences planeKernel planeDifferential ρ :=
  h.2.2.2.sobolev rational_sobolev

/-- The previous periodic sine choice also has the Sobolev limit.
Both hypotheses are returned on the same basis by joint_sine_result. -/
theorem sine_periodic_subsequences {α : ℝ} (hq : SineLines α φ τ q)
    (h : SineMeasures α φ τ q ρ) :
    Subsequences (projectedKernel unwind) (differential unwind) ρ := by
  have hc : Family 1 (projectedKernel unwind) (sine α φ τ) q ρ := by
    refine ⟨fun n i => (hq n i).2.2,fun n i => sine_entire _ _ _ _ _ _,
      fun n hn i => (h n hn i).2,?_⟩
    intro n hn i
    obtain ⟨r,j,k,u,_,he⟩ := (h n hn i).1
    exact ⟨_,_,_,he⟩
  exact hc.sine.sobolev sine_sobolev

/-- For hyperbolic weights the analytic specialization is needed only
to obtain the prescribed bases, not to differentiate their potentials. -/
theorem selected_subsequences {L M : ℕ → ℕ} {k s : ℕ} {t c : ℝ}
    {b d : ℕ → ℝ} {per : Bool}
    (S : ∀ n, Selected per (L n) (M n) k s t (b n) (d n))
    (hc : Tendsto (fun n => (M n:ℝ)/L n) atTop (𝓝 c))
    (i : ∀ n, Sector (L n) (M n)) :
    ∃ (ν : FiniteMeasure (OnePoint ℂ)) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (fun n => onSphere ((S (σ n)).μ (i (σ n)))
        ((S (σ n)).potential (i (σ n))).1) atTop (𝓝 ν) ∧
      (ν : Measure (OnePoint ℂ)).real Set.univ = c ∧
      LocalLimits (projectedKernel id) (fun n => (S (σ n)).μ (i (σ n))) ν ∧
      (∀ v : ℂ, DerivativeLimit (projectedKernel id) (differential id v) v
        (fun n => (S (σ n)).μ (i (σ n))) ν) ∧
      SobolevLimit (projectedKernel id) (differential id)
        (fun n => (S (σ n)).μ (i (σ n))) ν := by
  obtain ⟨ν,σ,hσ,hw,hm,hl,hd⟩ := Selected.all_limits S hc i
  exact ⟨ν,σ,hσ,hw,hm,hl,hd,hyperbolic_sobolev
    (fun n => ((S (σ n)).potential (i (σ n))).1) hw⟩

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.sobolev_of_weak
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.rational_sobolev
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.sine_sobolev
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.hyperbolic_sobolev
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Limits.sobolev
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.TrigData.subsequences
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.OpenData.subsequences
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.TwistData.subsequences
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.sine_periodic_subsequences
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.selected_subsequences
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint
end
