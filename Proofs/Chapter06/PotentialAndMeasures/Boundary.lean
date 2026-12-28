import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! Fixed order poles of the boundary factors. Uses the definition and
the isolated-zero alternative of David Loeffler and Stefan Kebekus,
Mathlib/Analysis/Meromorphic/Basic.lean (Mathlib v4.36.0, Apache 2.0).
The common exponent and outer disc are chosen before the test interval. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Set Filter Metric
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {ι : Type*} [Fintype ι]

theorem common_poles {b : ι → ℂ → ℂ} (hb : ∀ j, MeromorphicAt (b j) 0) :
    ∃ m : ℕ, ∀ j, AnalyticAt ℂ (fun z => z^m * b j z) 0 := by
  have he : ∀ᶠ m : ℕ in atTop, ∀ j, AnalyticAt ℂ (fun z => z^m * b j z) 0 := by
    apply eventually_all.mpr
    intro j
    obtain ⟨p,hp⟩ := hb j
    simp only [sub_zero,smul_eq_mul] at hp
    filter_upwards [eventually_ge_atTop p] with m hm
    have ha := (analyticAt_id.pow (m-p)).mul hp
    change AnalyticAt ℂ (fun z => z^(m-p) * (z^p * b j z)) 0 at ha
    simpa only [← mul_assoc,← pow_add,Nat.sub_add_cancel hm] using ha
  exact he.exists

/-- A common disc and rate for a fixed finite family of factors. Members
which are nonzero at the origin also have a lower bound on the whole disc.
The other nonzero germs may vanish there. -/
theorem common_disc {f : ι → ℂ → ℂ} (hf : ∀ j, AnalyticAt ℂ (f j) 0) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ j, ∀ z ∈ closedBall (0:ℂ) R,
      AnalyticAt ℂ (f j) z ∧ ‖f j z‖ ≤ Real.exp C ∧
      (f j 0 ≠ 0 → Real.exp (-C) ≤ ‖f j z‖) ∧
      (¬ (∀ᶠ w in 𝓝[≠] (0:ℂ), f j w = 0) → z ≠ 0 → f j z ≠ 0) := by
  have h₀ : ∀ᶠ C : ℝ in atTop, ∀ j, ‖f j 0‖ < Real.exp C ∧
      (f j 0 ≠ 0 → Real.exp (-C) < ‖f j 0‖) := by
    apply eventually_all.mpr
    intro j
    filter_upwards [eventually_gt_atTop (Real.log ‖f j 0‖),
      eventually_gt_atTop (-Real.log ‖f j 0‖)] with C hl hu
    by_cases h : f j 0 = 0
    · simp [h,Real.exp_pos]
    · have hp := norm_pos_iff.mpr h
      exact ⟨(Real.log_lt_iff_lt_exp hp).mp hl,
        fun _ => (Real.lt_log_iff_exp_lt hp).mp (by linarith)⟩
  obtain ⟨C,hC,hb⟩ := ((eventually_gt_atTop (0:ℝ)).and h₀).exists
  refine ⟨C,?_⟩
  suffices h : ∀ᶠ z : ℂ in 𝓝 0, ∀ j, AnalyticAt ℂ (f j) z ∧ ‖f j z‖ ≤ Real.exp C ∧
      (f j 0 ≠ 0 → Real.exp (-C) ≤ ‖f j z‖) ∧
      (¬ (∀ᶠ w in 𝓝[≠] (0:ℂ), f j w = 0) → z ≠ 0 → f j z ≠ 0) by
    obtain ⟨R,hR,hr⟩ := nhds_basis_closedBall.eventually_iff.mp h
    exact ⟨R,hC,hR,fun j z hz => hr hz j⟩
  apply eventually_all.mpr
  intro j
  have hc := (hf j).continuousAt.norm
  have hp : ∀ᶠ z in 𝓝 (0:ℂ), f j 0 ≠ 0 → Real.exp (-C) ≤ ‖f j z‖ := by
    by_cases h : f j 0 ≠ 0
    · filter_upwards [hc.eventually (Ioi_mem_nhds ((hb j).2 h))] with z hz
      exact fun _ => le_of_lt hz
    · exact Eventually.of_forall fun _ h' => (h h').elim
  have hn : ∀ᶠ z in 𝓝 (0:ℂ), ¬ (∀ᶠ w in 𝓝[≠] (0:ℂ), f j w = 0) → z ≠ 0 → f j z ≠ 0 := by
    rcases (hf j).eventually_eq_zero_or_eventually_ne_zero with h|h
    · exact Eventually.of_forall fun _ h' => (h' (h.filter_mono nhdsWithin_le_nhds)).elim
    · filter_upwards [eventually_nhdsWithin_iff.mp h] with z hz
      exact fun _ hne => hz hne
  filter_upwards [(hf j).eventually_analyticAt, hc.eventually (Iio_mem_nhds (hb j).1), hp, hn]
    with z ha hu hl hz
  exact ⟨ha,le_of_lt hu,hl,hz⟩

#print axioms common_poles
#print axioms common_disc
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
