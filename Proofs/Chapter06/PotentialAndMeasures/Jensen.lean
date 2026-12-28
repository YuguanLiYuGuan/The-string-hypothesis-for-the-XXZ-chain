import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounds for counts near the ends of the intervals in Theorem 6.3(3).

We use Stefan Kebekus's Jensen inequality `AnalyticOnNhd.sum_divisor_le` in
Mathlib/Analysis/Complex/JensenFormula.lean (Apache 2.0, mathlib v4.36.0,
https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/JensenFormula.lean#L384).
The small disc may contain extra zeros, including common zeros of the functions
used to represent a quotient. Only an injection into its zero set is needed. -/

noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Set Metric MeromorphicOn
set_option autoImplicit false

/-- Count distinct points by the sum of the orders of the zeros at their images. -/
private theorem points_le_divisor {ι : Type*} {s : Set ι} {φ : ι → ℂ}
    {H : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hH : AnalyticOnNhd ℂ H (closedBall a r)) (ha : H a ≠ 0)
    (hi : InjOn φ s) (hz : ∀ x ∈ s, φ x ∈ closedBall a r ∧ H (φ x) = 0) :
    s.Finite ∧ (s.ncard : ℤ) ≤ ∑ᶠ z, divisor H (closedBall a r) z := by
  classical
  let d := divisor H (closedBall a r)
  have hfin := d.finiteSupport (isCompact_closedBall a r)
  have hpos : ∀ z ∈ φ '' s, 1 ≤ d z := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hb, he⟩ := hz x hx
    have h0 : a ∈ closedBall a r := mem_closedBall_self hr.le
    have hn := hH.analyticOrderAt_ne_top_of_isPreconnected
      (convex_closedBall a r).isPreconnected h0 hb (by
        rw [(hH a h0).analyticOrderAt_eq_zero.mpr ha]
        exact WithTop.zero_ne_top)
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hn
    have hk0 : k ≠ 0 := by
      intro h
      apply (hH _ hb).analyticOrderAt_eq_zero.mp _ he
      rw [← hk, h, Nat.cast_zero]
    change 1 ≤ divisor H (closedBall a r) (φ x)
    rw [hH.divisor_apply hb, ← hk]
    simpa using (Int.ofNat_le.mpr (Nat.one_le_iff_ne_zero.mpr hk0))
  have hsub : φ '' s ⊆ Function.support d := fun z hz' =>
    ne_of_gt (lt_of_lt_of_le zero_lt_one (hpos z hz'))
  have hf := hfin.subset hsub
  refine ⟨hf.of_finite_image hi, ?_⟩
  rw [← hi.ncard_image, ncard_eq_toFinset_card _ hf]
  change (hf.toFinset.card : ℤ) ≤ ∑ᶠ z, d z
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset)
    (fun z hz' => hfin.mem_toFinset.mpr hz')]
  calc
    _ = ∑ _z ∈ hf.toFinset, (1 : ℤ) := by simp
    _ ≤ ∑ z ∈ hf.toFinset, d z := Finset.sum_le_sum fun z hz' =>
      hpos z (hf.mem_toFinset.mp hz')
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun z hz' => hfin.mem_toFinset.mpr (hsub (hf.mem_toFinset.mp hz')))
      (fun z _ _ => hH.divisor_nonneg z)

/-- A pointwise lower bound at the centre and an upper bound on the outer
circle control the number of positions in the smaller disc. -/
theorem jensen_position_count {ι : Type*} {s : Set ι} {φ : ι → ℂ} {L : ℕ}
    {C D r R : ℝ} {H : ℂ → ℂ} {a : ℂ} (hC : 0 ≤ C) (hL : 0 < L)
    (hr : 0 < r) (hrR : r < R) (hH : AnalyticOnNhd ℂ H (closedBall a R))
    (hu : ∀ z ∈ sphere a R, ‖H z‖ ≤ Real.exp (C * L))
    (hl : Real.exp (-(D * L)) ≤ ‖H a‖)
    (hi : InjOn φ s) (hz : ∀ x ∈ s, φ x ∈ closedBall a r ∧ H (φ x) = 0) :
    s.Finite ∧ (s.ncard : ℝ) / L ≤ (C + D) / Real.log (R / r) := by
  have hR := hr.trans hrR
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hp := (Real.exp_pos _).trans_le hl
  have ha := norm_pos_iff.mp hp
  obtain ⟨hf, hc⟩ := points_le_divisor hr
    (hH.mono (closedBall_subset_closedBall hrR.le)) ha hi hz
  have hj := AnalyticOnNhd.sum_divisor_le (r := r) (R := R)
    (by rwa [abs_of_pos hr]) (by rwa [abs_of_pos hr, abs_of_pos hR])
    (Real.one_le_exp_iff.mpr (mul_nonneg hC hL'.le))
    (f := H) (c := a) (by rwa [abs_of_pos hR]) ha (by rwa [abs_of_pos hR])
  rw [abs_of_pos hr] at hj
  have hlog : -(D * L) ≤ Real.log ‖H a‖ := (Real.le_log_iff_exp_le hp).mpr hl
  rw [Real.log_div (Real.exp_pos _).ne' hp.ne', Real.log_exp] at hj
  have hden := Real.log_pos ((one_lt_div hr).mpr hrR)
  refine ⟨hf, (div_le_iff₀ hL').mpr ?_⟩
  calc
    _ ≤ ((∑ᶠ z, divisor H (closedBall a r) z : ℤ) : ℝ) := by exact_mod_cast hc
    _ ≤ _ := hj
    _ ≤ ((C + D) * L) / Real.log (R / r) :=
      div_le_div_of_nonneg_right (by linarith) hden.le
    _ = _ := by ring

/-- The origin is the endpoint in a local coordinate. For each sufficiently
small radius the witness may depend on the sample, the radius and the length.
The same upper and lower exponential rates suffice at all these radii. -/
theorem endpoint_count {C D R ε : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hR : 0 < R) (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ L : ℕ, 0 < L →
      ∀ (H : ℂ → ℂ) (a : ℂ), ‖a‖ ≤ 2 * δ →
      AnalyticOnNhd ℂ H (closedBall 0 R) →
      (∀ z ∈ closedBall (0 : ℂ) R, ‖H z‖ ≤ Real.exp (C * L)) →
      Real.exp (-(D * L)) ≤ ‖H a‖ →
      ∀ (s : Set ℝ) (φ : ℝ → ℂ), InjOn φ s →
      (∀ x ∈ s, ‖φ x‖ ≤ δ ∧ H (φ x) = 0) → s.Finite ∧ (s.ncard : ℝ) / L ≤ ε := by
  let t := (C + D) / ε + 1
  have ht : 0 < t := add_pos_of_nonneg_of_pos (div_nonneg (add_nonneg hC hD) hε.le) one_pos
  have het := Real.exp_pos t
  refine ⟨min (R / 12) (R / (6 * Real.exp t)), by positivity, ?_⟩
  intro δ hδ hs L hL H a ha hH hu hl s φ hi hz
  obtain ⟨hs₁, hs₂⟩ := le_min_iff.mp hs
  have hin : closedBall a (R / 2) ⊆ closedBall (0 : ℂ) R := by
    apply closedBall_subset_closedBall'
    rw [dist_zero_right]
    linarith
  have hδ' : 0 < 3 * δ := by positivity
  have hδR : 3 * δ < R / 2 := by linarith
  obtain ⟨hf, hc⟩ := jensen_position_count hC hL hδ' hδR (hH.mono hin)
    (fun z h => hu z (hin (sphere_subset_closedBall h))) hl hi (fun x hx => by
      obtain ⟨h₁, h₂⟩ := hz x hx
      refine ⟨mem_closedBall_iff_norm.mpr ?_, h₂⟩
      exact (norm_sub_le _ _).trans (by linarith))
  have hlog : t ≤ Real.log (R / 2 / (3 * δ)) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hδ']
    have := (le_div_iff₀ (by positivity : 0 < 6 * Real.exp t)).mp hs₂
    linarith
  refine ⟨hf, hc.trans ((div_le_iff₀ (ht.trans_le hlog)).mpr ?_)⟩
  rw [mul_comm, ← div_le_iff₀ hε]
  exact (le_add_of_nonneg_right zero_le_one).trans hlog

#print axioms jensen_position_count
#print axioms endpoint_count
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
