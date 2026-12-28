import XXZ.PhaseFourGAnglePotentialOccupation
import XXZ.PhaseFourSiteStripLimit
import XXZ.PhaseFourStationWindows

/-! Step 70, step70_assignment.md §5 and step70_det.md §2.
Apply the simultaneous estimates for the physical characters. No
occupation or phase estimate is assumed. For the fixed window the
larger interval [l/2,M+l/2] contains all the selected centres. -/
noncomputable section
open Set Metric Filter MeasureTheory Real
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian Assignment Harmonic Fusion
open Contour Contour.Extension Phase
attribute [local instance] XXZ.Step70.Harmonic.period

variable {α l M c : ℝ} {β : ℕ → ℝ} {j k : ℕ} {E : ∀ n, Finset (Word n)}
  (d : ∀ n, Step65.Physical.Data n (β n))

theorem actual_characters (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hβ : Tendsto β atTop (𝓝 α)) (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1)
    (hi' : ∀ n, Irrational (β n)) :
    ∃ E : ∀ n, Finset (Word n),
      Tendsto (fun n => fraction (E n)) atTop (𝓝 0) ∧ RegularCharacters d α E := by
  obtain ⟨E,hE,h⟩ := Fusion.Band.actual d hα hi hβ hm hi'
  refine ⟨E,budget_fraction (Eventually.of_forall hE),?_⟩
  intro w hw
  obtain ⟨hs,ho⟩ := h w hw
  exact ⟨hs,(Measure.ae_ne volume (0:ℝ)).mono ho⟩

theorem actual_occupation (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hβ : Tendsto β atTop (𝓝 α)) (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1)
    (hi' : ∀ n, Irrational (β n)) (hc : 0 < c) (ht : ∀ᶠ n in atTop, Termwise.admissible c n (β n)) :
    Occupation α (observed d hα hi) := by
  obtain ⟨E,hE,h⟩ := actual_characters d hα hi hβ hm hi'
  exact occupation d hα hi hβ hm hi' hc ht hE h

theorem unit_interval {a : ℝ} (h : a ∈ Ioo (0:ℝ) (1/2)) : a ∈ Ioo (0:ℝ) 1 :=
  ⟨h.1,by linarith [h.2]⟩

/-- The remaining fixed-window statement uses the actual observations
constructed from the physical characters. -/
def FixedPhysical : Prop := ∀ (a : ℝ) (ha : a ∈ Ioo (0:ℝ) (1/2)) (hi : Irrational a),
  ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 a) →
  (∀ n, u n ∈ Ioo (0:ℝ) (1/2) ∧ Irrational (u n)) →
  (∃ c, 0 < c ∧ ∀ᶠ n in atTop, Termwise.admissible c n (u n)) →
  ∀ s : ∀ n, Step65.Physical.Data n (u n), ∃ C : ℝ,
    FixedWindowEstimate a C (observed s (unit_interval ha) hi) (fun n => (s n).logRate)

theorem statistics_of_fixed (h : FixedPhysical) : Step65.Station.Statistics := by
  intro a ha hi u hu hv ht s
  obtain ⟨C,hC⟩ := h a ha hi u hu hv ht s
  obtain ⟨c,hc,hc'⟩ := ht
  exact ⟨C,observed s (unit_interval ha) hi,
    actual_occupation s (unit_interval ha) hi hu (fun n => unit_interval (hv n).1)
      (fun n => (hv n).2) hc hc',hC⟩

variable (w : ∀ n, Word n)

def centrePhase (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (l : ℝ) (j n : ℕ) :=
  let t := atRow hα hi j
  realPhase t.σ n (l/2) (sampleFactors d w t n).psi

theorem phase_limit (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hβ : Tendsto β atTop (𝓝 α)) (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1)
    (hi' : ∀ n, Irrational (β n)) (h : RegularCharacters d α E)
    (hw : ∀ᶠ n in atTop, w n ∉ E n) (hl : 0 < l) (hM : l ≤ M) (j : ℕ) :
    TendstoUniformlyOn (fun n => deriv (centrePhase d w hα hi l j n))
      (atRow hα hi j).phaseDensity atTop (Icc (l/2) (M+l/2)) := by
  have hM' : l/2 ≤ M+l/2 := by linarith
  let t := atRow hα hi j
  obtain ⟨hf,ho⟩ := h w hw
  have hs := localError_of_small d w hf
  obtain ⟨r,_,hr,_,hb⟩ := psi_bounds d w t hi hβ hm hi' hs (half_pos hl) hM'
  exact (limits_of_adjacent d w t hi hβ hm hi' (half_pos hl) hM' hs ho).realPhase_deriv
    (hb.mono fun _ hn x hx => ((hn x hx).2.2 _ (mem_ball_self hr)).1)

theorem centres_spaced (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hβ : Tendsto β atTop (𝓝 α)) (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1)
    (hi' : ∀ n, Irrational (β n)) (h : RegularCharacters d α E)
    (hw : ∀ᶠ n in atTop, w n ∉ E n) (hl : 0 < l) (hM : l ≤ M) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      Spaced (centres d hα hi l M n (w n) j) (fun _ => ()) id (n*C) := by
  obtain ⟨_,C,hc,hC,h'⟩ := phaseDerivative_bounds hα hi j (by linarith : l/2 ≤ M+l/2)
    (phase_limit d w hα hi hβ hm hi' h hw hl hM j)
  refine ⟨C,hC,?_⟩
  filter_upwards [h',eventually_gt_atTop 0] with n hn hn'
  have hs := centres_spec d hα hi l M n (w n) j
  exact phase_spaced hn' (fun x hx => ⟨hc.trans (hn x hx).1,(hn x hx).2⟩)
    (fun x hx => (hs x hx).1) (injOn_id _) (fun x hx => (hs x hx).2.1)

theorem centres_hits (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hβ : Tendsto β atTop (𝓝 α)) (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1)
    (hi' : ∀ n, Irrational (β n)) (h : RegularCharacters d α E)
    (hw : ∀ᶠ n in atTop, w n ∉ E n) (hl : 0 < l) (hM : l ≤ M) (hne : j ≠ k) :
    Tendsto (fun n => ((Booking.hits (centres d hα hi l M n (w n) j)
      (centres d hα hi l M n (w n) k) id id n).card:ℝ)/n) atTop (𝓝 0) := by
  have hp := phase_limit d w hα hi hβ hm hi' h hw hl hM
  refine Booking.hits_card_limit (x:=fun _ => id) (y:=fun _ => id)
    (I:=fun n => centres d hα hi l M n (w n) j)
    (J:=fun n => centres d hα hi l M n (w n) k)
    hα hi hne (half_pos hl) (by linarith : l/2 ≤ M+l/2)
    (show Tendsto (fun n : ℕ => n) atTop atTop from tendsto_id) (hp j) (hp k)
    (Eventually.of_forall fun _ => (injOn_id _)) ?_ ?_
  · exact Eventually.of_forall fun n x hx =>
      ⟨(centres_spec d hα hi l M n (w n) j x hx).1,(centres_spec d hα hi l M n (w n) j x hx).2.1⟩
  exact Eventually.of_forall fun n x hx =>
    ⟨(centres_spec d hα hi l M n (w n) k x hx).1,(centres_spec d hα hi l M n (w n) k x hx).2.1⟩

end XXZ.Step70.Angles.Potential
end
