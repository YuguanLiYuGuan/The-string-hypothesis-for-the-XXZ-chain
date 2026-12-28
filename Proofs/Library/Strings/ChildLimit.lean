import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-! Lemma 5.2, at every point where the three logarithmic limits and
the finite segment identity hold. The scale is allowed to be any
sequence tending to positive infinity (in the paper r*L). -/
noncomputable section
namespace XXZ.StringsIX.Child
open Filter
open scoped Topology
variable {s : ℕ → ℝ} {a z w : ℕ → ℂ} {g e b : ℝ}

def HasRate (s : ℕ → ℝ) (a : ℕ → ℂ) (e : ℝ) :=
  Tendsto (fun n => Real.log ‖a n‖ / s n) atTop (𝓝 e)
theorem small (hs : Tendsto s atTop atTop) (ha : HasRate s a e) (he : e < 0) :
    Tendsto a atTop (𝓝 0) := by
  unfold HasRate at ha
  have H : Tendsto (fun n => Real.log ‖a n‖) atTop atBot := by
    refine (ha.neg_mul_atTop he hs).congr' ?_
    filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (Real.tendsto_exp_atBot.comp H).congr' ?_
  filter_upwards [H.eventually (eventually_lt_atBot 0)] with n hn
  exact Real.exp_log (norm_pos_iff.mpr (fun h => by simp [h] at hn))

theorem small_add (hs : Tendsto s atTop atTop) (ha : HasRate s a e) (he : e < 0) :
    HasRate s (fun n => 1 + a n) 0 ∧ ∀ᶠ n in atTop, 1 + a n ≠ 0 := by
  have h : Tendsto (fun n => 1+a n) atTop (𝓝 (1:ℂ)) := by
    simpa using (small hs ha he).const_add 1
  exact ⟨(h.norm.log (by simp)).div_atTop hs,h.eventually_ne one_ne_zero⟩

theorem large_add (hs : Tendsto s atTop atTop) (ha : HasRate s a e) (he : 0 < e) :
    HasRate s (fun n => 1 + a n) e ∧ ∀ᶠ n in atTop, 1 + a n ≠ 0 := by
  have hi : HasRate s (fun n => (a n)⁻¹) (-e) := by
    unfold HasRate at *
    simpa only [norm_inv, Real.log_inv,neg_div] using ha.neg
  obtain ⟨hr,hn⟩ := small_add hs hi (neg_neg_of_pos he)
  unfold HasRate at ha hr
  have hp := ha.eventually (lt_mem_nhds he)
  have hb : ∀ᶠ n in atTop, a n ≠ 0 ∧ 1+(a n)⁻¹ ≠ 0 ∧ 1+a n = a n*(1+(a n)⁻¹) := by
    filter_upwards [hp,hn] with n hN hn'
    have h : a n ≠ 0 := fun heq => by simp [heq] at hN
    exact ⟨h,hn',by rw [mul_add,mul_one,mul_inv_cancel₀ h,add_comm]⟩
  refine ⟨?_,hb.mono fun n h => by rw [h.2.2]; exact mul_ne_zero h.1 h.2.1⟩
  have hsum := ha.add hr
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hb] with n h
  rw [h.2.2,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr h.1)
    (norm_ne_zero_iff.mpr h.2.1),add_div]

theorem ratio (ha : HasRate s a e) (hz : HasRate s z b)
    (hna : ∀ᶠ n in atTop, a n ≠ 0) (hnz : ∀ᶠ n in atTop, z n ≠ 0) :
    HasRate s (fun n => a n / z n) (e-b) := by
  unfold HasRate at *
  refine (ha.sub hz).congr' ?_
  filter_upwards [hna,hnz] with n h k
  rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr h) (norm_ne_zero_iff.mpr k),sub_div]

theorem propagate (hs : Tendsto s atTop atTop) (hg : 0 < g)
    (ha : HasRate s a (-g)) (hz : HasRate s z e) (hw : HasRate s w (-b))
    (hnz : ∀ᶠ n in atTop, z n ≠ 0)
    (hid : ∀ᶠ n in atTop, w n = (1 + a n) / (1 + a n / z n)) :
    (b ≠ 0 → e ≤ -g) ∧ (b < 0 → e = -g) := by
  have hna : ∀ᶠ n in atTop, a n ≠ 0 := by
    unfold HasRate at ha
    filter_upwards [ha.eventually (gt_mem_nhds (neg_lt_zero.mpr hg))] with n h
    exact fun h0 => by simp [h0] at h
  have hd := ratio ha hz hna hnz
  have hu := small_add hs ha (neg_lt_zero.mpr hg)
  have test (d : ℝ) (h : HasRate s (fun n => 1+a n/z n) d ∧
      ∀ᶠ n in atTop, 1+a n/z n ≠ 0) : b = d := by
    have h' := ratio hu.1 h.1 hu.2 h.2
    unfold HasRate at h' hw
    have hh := tendsto_nhds_unique (hw.congr' (hid.mono (fun n hn => congrArg (fun x : ℂ => Real.log ‖x‖ / s n) hn))) h'
    linarith
  rcases lt_trichotomy e (-g) with he|he|he
  · have hb := test _ (large_add hs hd (by linarith))
    exact ⟨fun _ => he.le,fun h => by linarith⟩
  · exact ⟨fun _ => he.le,fun _ => he⟩
  · have hb := test _ (small_add hs hd (by linarith))
    exact ⟨fun h => (h hb).elim,fun h => by linarith⟩

/-- Apply the implication on the same full-measure set for all segment lengths.
Use the a.e. filter of the observation measure or any finer filter. -/
theorem propagate_eventually {X : Type*} {μ : Filter X} {a z w : ℕ → X → ℕ → ℂ}
    {g e b : ℕ → X → ℝ} (hs : Tendsto s atTop atTop)
    (h : ∀ᶠ x in μ, ∀ n : ℕ, 2 ≤ n → 0 < g n x ∧
      HasRate s (a n x) (-g n x) ∧ HasRate s (z n x) (e n x) ∧
      HasRate s (w n x) (-b n x) ∧
      (∀ᶠ L in atTop, z n x L ≠ 0) ∧
      ∀ᶠ L in atTop, w n x L = (1 + a n x L) / (1 + a n x L / z n x L)) :
    ∀ᶠ x in μ, ∀ n : ℕ, 2 ≤ n →
      (b n x ≠ 0 → e n x ≤ -g n x) ∧ (b n x < 0 → e n x = -g n x) := by
  filter_upwards [h] with x hx n hn
  obtain ⟨hg,ha,hz,hw,hne,hid⟩ := hx n hn
  exact propagate hs hg ha hz hw hne hid

#print axioms propagate_eventually
#print axioms small_add
#print axioms large_add
#print axioms propagate
end XXZ.StringsIX.Child
end
