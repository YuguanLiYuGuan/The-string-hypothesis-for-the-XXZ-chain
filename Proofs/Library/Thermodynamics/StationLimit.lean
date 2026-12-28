import XXZ.PhaseFourGAngleEntryFinal
import XXZ.PhaseFourStationWindows
import XXZ.PhaseFourDetOrbitDisks

/-! From the regular estimates and the exceptional nodes to all
real parameters. The support and Lp results need no node estimate. -/
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ENNReal
namespace XXZ.Step65.Station
open Step33 Step37 Orbits Step70 Step70.Angles Step70.Termwise Step70.Shift Arithmetic Arithmetic.Near

theorem integrated : evaluation :=
  fun _ _ hp hs hr => scatteringIntegral_eq_rationalDetValue hp (by omega) hr

theorem System.ordinary (h : System) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ k, ∀ᶠ n in atTop, RegularDisks n c k := by
  obtain ⟨c,hc,k,hr⟩ := h.regularData
  refine ⟨60+9*c,by positivity,9*k,?_⟩
  filter_upwards [hr,eventually_ge_atTop 1] with n h hn using h.disks hn hc

def Nodes : Prop := ∃ c : ℝ, 1 ≤ c ∧ ∀ᶠ n in atTop, NodeDisks n c

theorem System.interval (h : System) (he : Nodes) :
    ∃ C : ℝ, ∀ᶠ n in atTop, IntervalEstimate n C := by
  obtain ⟨d,hd,k,hr⟩ := h.ordinary
  obtain ⟨c,hc,ht⟩ := he
  refine ⟨d+(k+1:ℝ)*(2*c+1),?_⟩
  filter_upwards [hr,ht,eventually_gt_atTop 0] with n h1 h2 hn using
    Orbits.interval hn hc hd h2 h1

theorem System.segment (h : System) (hs : Statistics)
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) {μ : ProbabilityMeasure ℂ}
    (hw : Tendsto (jointLaw ∘ j) atTop (𝓝 μ)) : Segment μ :=
  Step65.segment (typical integrated (h.windows' hs)) hj hw

theorem System.orders (h : System) (hs : Statistics)
    {r : ℝ} (hr : 0 < r) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ x ∈ Icc (-1:ℝ) 1,
      c * (Step33.dimR n * (n:ℝ)^2) ≤ localOrder n x r :=
  Step65.orders (typical integrated (h.windows' hs)) hr

theorem System.lp (h : System) (hs : Statistics)
    {p : ℝ≥0∞} (hle : 1 ≤ p) (ht : p ≠ ∞) :
    MemLp G p angles ∧ Tendsto (fun n => eLpNorm (Gfinite n - G) p angles) atTop (𝓝 0) :=
  Step65.lp (typical integrated (h.windows' hs)) hle ht

theorem System.moving (h : System) (hs : Statistics)
    (hn : Nodes) : MovingIrrational := by
  obtain ⟨_,hc⟩ := h.interval hn
  exact Step65.moving integrated (h.windows' hs) hc

theorem System.thermal (h : System) (hs : Statistics)
    (hn : Nodes) (hr : FixedRational) : ThermalLimit G :=
  all_fixed hr (h.moving hs hn)
end XXZ.Step65.Station
end
