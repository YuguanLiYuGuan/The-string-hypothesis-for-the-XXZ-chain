import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Step 70, step70_assignment.md §4. Count zeros with multiplicity
on compact sets. If the closed annulus between r and 2r is zero-free,
the difference of two Jensen formulas equals the count times log 2.
The formula includes the case of a zero at the common center. -/
noncomputable section
open Filter MeromorphicAt MeasureTheory MeromorphicOn Metric Real Set
open scoped Topology
namespace XXZ.Step70.Angles.Rouche

def count (f : ℂ → ℂ) (K : Set ℂ) : ℤ := ∑ᶠ z, divisor f K z

variable {f g : ℂ → ℂ} {K : Set ℂ} {a z : ℂ} {r : ℝ}

theorem divisor_zero (hf : AnalyticOnNhd ℂ f K) (hz : f z ≠ 0) :
    divisor f K z = 0 := by
  by_cases hk : z ∈ K
  · rw [hf.divisor_apply hk,(hf z hk).analyticOrderAt_eq_zero.mpr hz]
    simp
  exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hk

theorem count_nonneg (hf : AnalyticOnNhd ℂ f K) : 0 ≤ count f K :=
  finsum_nonneg fun z => hf.divisor_nonneg z

theorem count_zero (hf : AnalyticOnNhd ℂ f K) (h : ∀ z ∈ K, f z ≠ 0) :
    count f K = 0 := by
  apply finsum_eq_zero_of_forall_eq_zero
  intro z
  by_cases hk : z ∈ K
  · exact divisor_zero hf (h z hk)
  exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hk

private theorem jensen (hf : AnalyticOnNhd ℂ f (closedBall a r)) (hr : 0 < r) :
    circleAverage (fun z => log ‖f z‖) a r =
    (∑ᶠ z, (divisor f (closedBall a r) z:ℝ) * (log r - log ‖a-z‖)) +
      log ‖meromorphicTrailingCoeffAt f a‖ := by
  have hh : MeromorphicOn f (closedBall a |r|) := by
    rw [abs_of_pos hr]
    exact hf.meromorphicOn
  have he := hh.circleAverage_log_norm hr.ne'
  rw [abs_of_pos hr] at he
  rw [he,countingFunction_finsum_eq_finsum_add hr.ne'
    ((divisor f (closedBall a r)).finiteSupport (isCompact_closedBall a r))]

private theorem agree (hf : AnalyticOnNhd ℂ f (closedBall a (2*r))) (hr : 0 < r)
    (hz : ∀ z ∈ closedBall a (2*r), r ≤ dist z a → f z ≠ 0) (z : ℂ) :
    divisor f (closedBall a (2*r)) z = divisor f (closedBall a r) z := by
  have hsub : closedBall a r ⊆ closedBall a (2*r) := closedBall_subset_closedBall (by linarith)
  have hs := hf.mono hsub
  by_cases h0 : z ∈ closedBall a r
  · rw [hf.divisor_apply (hsub h0),hs.divisor_apply h0]
  rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ h0]
  by_cases h1 : z ∈ closedBall a (2*r)
  · exact divisor_zero hf (hz z h1 (le_of_not_ge (by rwa [← mem_closedBall])))
  exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ h1

theorem jensen_difference (hf : AnalyticOnNhd ℂ f (closedBall a (2*r))) (hr : 0 < r)
    (hz : ∀ z ∈ closedBall a (2*r), r ≤ dist z a → f z ≠ 0) :
    circleAverage (fun z => log ‖f z‖) a (2*r) - circleAverage (fun z => log ‖f z‖) a r =
      (count f (closedBall a r):ℝ) * log 2 := by
  have hs := hf.mono (closedBall_subset_closedBall (by linarith : r ≤ 2*r))
  have hfin := (divisor f (closedBall a r)).finiteSupport (isCompact_closedBall a r)
  have he : (count f (closedBall a r):ℝ) = ∑ᶠ z, (divisor f (closedBall a r) z:ℝ) :=
    map_finsum (Int.castRingHom ℝ) hfin
  rw [jensen hf (by linarith),jensen hs hr,add_sub_add_right_eq_sub,he,finsum_mul]
  simp_rw [agree hf hr hz]
  rw [← finsum_sub_distrib]
  · refine finsum_congr fun z => ?_
    rw [log_mul (by norm_num) hr.ne']
    ring
  all_goals
    refine hfin.subset ?_
    intro z hz
    simp only [Function.mem_support] at hz ⊢
    intro he
    simp [he] at hz

/-- Relative error ≤ 1/5 on the annulus. -/
def Near (f g : ℂ → ℂ) (z : ℂ) : Prop :=
  f z ≠ 0 ∧ ‖g z-f z‖ ≤ ‖f z‖/5

theorem Near.ne (h : Near f g z) : g z ≠ 0 := by
  intro he
  have hu := h.2
  rw [he,zero_sub,norm_neg] at hu
  linarith [norm_pos_iff.mpr h.1]

private theorem Near.bounds (h : Near f g z) :
    ‖g z‖ ≤ ‖f z‖*(5/4) ∧ ‖f z‖ ≤ ‖g z‖*(5/4) := by
  have hh := (abs_norm_sub_norm_le (g z) (f z)).trans h.2
  rw [abs_le] at hh
  constructor <;> linarith [norm_nonneg (f z)]

private theorem average_le (hf : AnalyticOnNhd ℂ f (closedBall a r))
    (hg : AnalyticOnNhd ℂ g (closedBall a r)) (hr : 0 < r)
    (hu : ∀ z ∈ sphere a r, g z ≠ 0 ∧ ‖g z‖ ≤ ‖f z‖*(5/4)) :
    circleAverage (fun z => log ‖g z‖) a r ≤
      circleAverage (fun z => log ‖f z‖) a r + log (5/4) := by
  have hi : CircleIntegrable (fun z => log ‖f z‖) a r :=
    (hf.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm_of_nonneg hr.le
  have hj : CircleIntegrable (fun z => log ‖g z‖) a r :=
    (hg.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm_of_nonneg hr.le
  have hc := circleIntegrable_const (log (5/4)) a r
  rw [← circleAverage_const (log (5/4)) a r,← circleAverage_add hi hc]
  apply circleAverage_mono hj (hi.add hc)
  rw [abs_of_pos hr]
  intro z hz
  obtain ⟨hn,hb⟩ := hu z hz
  have hp := norm_pos_iff.mpr hn
  have hf' : 0 < ‖f z‖ := by linarith
  change log ‖g z‖ ≤ log ‖f z‖ + log (5/4)
  rw [← log_mul hf'.ne' (by norm_num)]
  exact log_le_log hp hb

private theorem average_close (hf : AnalyticOnNhd ℂ f (closedBall a r))
    (hg : AnalyticOnNhd ℂ g (closedBall a r)) (hr : 0 < r)
    (hu : ∀ z ∈ sphere a r, Near f g z) :
    |circleAverage (fun z => log ‖g z‖) a r - circleAverage (fun z => log ‖f z‖) a r| ≤
      log (5/4) := by
  have h1 := average_le hf hg hr (fun z hz => ⟨(hu z hz).ne,(hu z hz).bounds.1⟩)
  have h2 := average_le hg hf hr (fun z hz => ⟨(hu z hz).1,(hu z hz).bounds.2⟩)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem count_ball_eq (hf : AnalyticOnNhd ℂ f (closedBall a (2*r)))
    (hg : AnalyticOnNhd ℂ g (closedBall a (2*r))) (hr : 0 < r)
    (hu : ∀ z ∈ closedBall a (2*r), r ≤ dist z a → Near f g z) :
    count g (closedBall a r) = count f (closedBall a r) := by
  have hs : closedBall a r ⊆ closedBall a (2*r) := closedBall_subset_closedBall (by linarith)
  have h1 := average_close hf hg (by linarith) (fun z hz =>
    hu z (sphere_subset_closedBall hz) (by linarith [mem_sphere.mp hz]))
  have h2 := average_close (hf.mono hs) (hg.mono hs) hr (fun z hz =>
    hu z (hs (sphere_subset_closedBall hz)) (mem_sphere.mp hz).ge)
  have h3 := jensen_difference hf hr (fun z hz h => (hu z hz h).1)
  have h4 := jensen_difference hg hr (fun z hz h => (hu z hz h).ne)
  have h5 : 2*log (5/4) < log 2 := by
    rw [two_mul,← log_mul (by norm_num) (by norm_num)]
    exact log_lt_log (by norm_num) (by norm_num)
  have h6 : |((count g (closedBall a r) - count f (closedBall a r):ℤ):ℝ)| < 1 := by
    rw [Int.cast_sub,abs_lt]
    rw [abs_le] at h1 h2
    have hp : 0 < log 2 := log_pos (by norm_num)
    constructor <;> apply lt_of_mul_lt_mul_right _ hp.le <;> linarith
  have h7 : |count g (closedBall a r) - count f (closedBall a r)| < 1 := by exact_mod_cast h6
  rw [abs_lt] at h7
  omega

end XXZ.Step70.Angles.Rouche
end
