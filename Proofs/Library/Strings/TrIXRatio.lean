import StringsIX.TrIXDiv
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace XXZ.StringsIX.TraceLimit
open Complex Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 900000
variable {n k m : ℕ} {x y d C B r q p : ℝ} {t : ℂ} {f : ℂ → ℂ}
variable {Z A : ℕ → ℂ → ℂ}

theorem zero_free (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1)
    (hx : 0 ≤ x) (hzero : ∀ w, Z 0 w = 1) (hz : ∀ n, Z n 0 = 1) (hc : ∀ n, ContinuousAt (Z n) 0)
    (he : ∀ᶠ t in 𝓝 (0:ℂ), ∀ n : ℕ, ‖delta Z (nextZ Z) n t‖ ≤ x*(q*p^2)^n) :
    ∀ᶠ t in 𝓝 (0:ℂ), ∀ n, p^n ≤ ‖Z n t‖ := by
  let a := (x / p) / (1-q)
  have ha : 0 ≤ a := div_nonneg (div_nonneg hx hp.le) (sub_nonneg.mpr hq'.le)
  obtain ⟨m,hm⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul a).eventually
    (gt_mem_nhds (show a*0 < 1-p by rw [mul_zero]; linarith))).exists
  have hfin : ∀ᶠ t in 𝓝 (0:ℂ), ∀ n ∈ Finset.range (m+1), p^n ≤ ‖Z n t‖ := by
    refine (eventually_all_finset (Finset.range (m+1))).mpr ?_
    intro n _
    by_cases hn : n = 0
    · subst n
      exact Eventually.of_forall fun t => by rw [hzero,norm_one,pow_zero]
    have hh : p^n < ‖Z n 0‖ := by
      rw [hz,norm_one]
      exact pow_lt_one₀ hp.le hp' hn
    exact ((hc n).norm.eventually (lt_mem_nhds hh)).mono fun _ h => le_of_lt h
  have hr : ContinuousAt (fun t => ‖ratios Z (nextZ Z) m t - 1‖) 0 :=
    (((hc _).div (hc m) (by rw [hz];exact one_ne_zero)).sub continuousAt_const).norm
  have hm' : ‖ratios Z (nextZ Z) m 0 - 1‖ < 1-p-a*q^m := by
    simp only [ratios,nextZ,hz,div_one,sub_self,norm_zero]
    exact sub_pos.mpr hm
  filter_upwards [he,hfin,hr.eventually (gt_mem_nhds hm')] with t ht hf h₀ n
  by_cases hl : n ≤ m
  · exact hf n (Finset.mem_range.mpr (by omega))
  suffices ∀ n, m ≤ n → p^n ≤ ‖Z n t‖ ∧ ‖ratios Z (nextZ Z) n t-1‖ ≤ 1-p-a*q^n from
    (this n (by omega)).1
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact ⟨hf _ (Finset.mem_range.mpr (by omega)),h₀.le⟩
  | succ j _ ih =>
    have hn := next_lower hp ih.1 (ih.2.trans (sub_le_self _ (by positivity)))
    refine ⟨hn,?_⟩
    have hqj := ratio_bound hp ih.1 hn (ht j)
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hqj ih.2).trans ?_)
    have haux : a*(1-q) = x / p := div_mul_cancel₀ _ (sub_pos.mpr hq').ne'
    rw [pow_succ]
    linarith [congrArg (fun w => w*q^j) haux]

#print axioms zero_free
end XXZ.StringsIX.TraceLimit
end
