import StringsIX.OpSegLaw

/-! Apply the finite count with threshold exp(-sqrt L). On a period
the two endpoint estimates supply the initial comparison. Every
strict subsegment then has the claimed potential difference. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Data
open Filter Finset
open scoped Topology
set_option maxHeartbeats 1150000

variable {T α : Type} [TopologicalSpace T] {d : Data T α} {i j a b : ℕ}

theorem threshold (d : Data T α) (t : T) {L : α → ℝ}
    (hL : ∀ᶠ x in d.law t, L x ≤ d.s t x) :
    ∀ᶠ x in d.law t, 28*Real.exp (-d.γ*d.s t x) ≤ Real.exp (-Real.sqrt (L x)) := by
  have hg := d.pos
  filter_upwards [hL,(d.scale t).eventually (eventually_ge_atTop (4/d.γ^2)),
      (d.scale t).eventually (eventually_ge_atTop (2*Real.log 28 / d.γ))] with x hx h₁ h₂
  have hs : 0 ≤ d.s t x := le_trans (by positivity) h₁
  have h₁' := (div_le_iff₀ (by positivity : 0 < d.γ^2)).mp h₁
  have h₂' := (div_le_iff₀ hg).mp h₂
  have hk : Real.sqrt (L x) ≤ d.γ/2 * d.s t x := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_right h₁' hs]⟩
  rw [← Real.exp_log (by norm_num : (0:ℝ) < 28),← Real.exp_add,Real.exp_le_exp]
  linarith

theorem near_Z_rate (t : T)
    (hn : ∀ᶠ x in d.law t, Near (d.q t x) (d.h t x) (Real.exp (-d.γ*d.s t x)) a b) :
    Rate (d.law t) (d.s t) (fun x => Z (d.q t x) (d.h t x) a b) 0 := by
  have hz : Tendsto (fun x => Z (d.q t x) (d.h t x) a b) (d.law t) (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hδ := (d.tolerance t).const_mul 28
    rw [mul_zero] at hδ
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hδ
    filter_upwards [hn] with x hx
    exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) hx
  exact (hz.norm.log (by simp)).div_atTop (d.scale t)

theorem difference_of_near (e : d.Pair a b) (t : T)
    (hn : ∀ᶠ x in d.law t, Near (d.q t x) (d.h t x) (Real.exp (-d.γ*d.s t x)) a b) :
    Rate (d.law t) (d.s t) (fun x => d.q t x b / d.q t x (a+1)) (e.a t - d.H a) := by
  have hz := near_Z_rate t hn
  have ha := e.left t
  have hb := d.edge t a
  unfold Rate at *
  have he := (ha.sub hb).sub hz
  rw [sub_zero] at he
  refine he.congr' ?_
  filter_upwards [e.regular t] with x hx
  obtain ⟨⟨hA,_⟩,hh,_⟩ := factors_ne hx
  obtain ⟨⟨_,hq⟩,hq',_⟩ := endpoints_ne hx
  have h := log_difference hx (d.s t x)
  rw [norm_div,Real.log_div (norm_ne_zero_iff.mpr hA) (norm_ne_zero_iff.mpr hh),sub_div] at h
  rw [norm_div,Real.log_div (norm_ne_zero_iff.mpr hq) (norm_ne_zero_iff.mpr hq'),sub_div,h]

variable [PreconnectedSpace T]

open Classical in
theorem Comparisons.count_exp (c : Comparisons d i j) (t : T) {L : α → ℝ}
    (hL : ∀ᶠ x in d.law t, L x ≤ d.s t x) (D : ℕ) (S : Finset ℕ)
    (hS : ∀ a ∈ S, i ≤ a ∧ a+D ≤ j) :
    ∀ᶠ x in d.law t, (S.filter fun a => Strict d.H a (a+D) ∧
      Real.exp (-Real.sqrt (L x)) < ‖Z (d.q t x) (d.h t x) a (a+D)-1‖ +
        ‖W (d.q t x) (d.h t x) a (a+D)-1‖).card ≤ 1 :=
  c.count t (d.threshold t hL) D S hS

theorem Comparisons.period_difference (c : Comparisons d i j) (t : T)
    (hc : ∀ᶠ x in d.law t, ∃ ω : ℂ, ω^2 = 1 ∧
      d.q t x j = ω * d.q t x i ∧ d.q t x (j+1) = ω * d.q t x (i+1) ∧
      ‖C (d.q t x) (d.h t x) i j / d.h t x i‖ +
        ‖C (d.q t x) (d.h t x) i j / d.h t x j‖ ≤ 28*Real.exp (-d.γ*d.s t x))
    (ha : i ≤ a) (hb : b ≤ j) (hs : Strict d.H a b) (e : d.Pair a b) :
    Rate (d.law t) (d.s t) (fun x => d.q t x b / d.q t x (a+1)) (e.a t - d.H a) := by
  obtain ⟨outer⟩ := c.pairs i j le_rfl le_rfl c.strict
  apply difference_of_near e t
  refine (c.rational_near t ?_).mono fun _ h => h a b ha hb hs
  filter_upwards [outer.regular t,hc] with x hx hc'
  obtain ⟨ω,ho,h1,h2,h3⟩ := hc'
  obtain ⟨hi,hj⟩ := (factors_ne hx).2
  obtain ⟨⟨hq,_⟩,hq',_⟩ := endpoints_ne hx
  exact period_near c.strict.1 ho hi hj hq hq' h1 h2 h3

#print axioms XXZ.StringsIX.Segment.Data.threshold
#print axioms XXZ.StringsIX.Segment.Data.difference_of_near
#print axioms XXZ.StringsIX.Segment.Data.Comparisons.count_exp
#print axioms XXZ.StringsIX.Segment.Data.Comparisons.period_difference
end XXZ.StringsIX.Segment.Data
end
