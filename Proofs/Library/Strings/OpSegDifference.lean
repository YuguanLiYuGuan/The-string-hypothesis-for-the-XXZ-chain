import StringsIX.OpSegProbability

/-! Once the integrated exceptional probability tends to zero, the
normalized logarithm of Z tends to zero on strict segments. The
difference of the two normalized logarithms of q then has the same
limit in measure as the normalized logarithm of A divided by h₀. -/
noncomputable section
namespace XXZ.StringsIX.Segment
open MeasureTheory Filter Finset
open scoped Topology Classical
set_option maxHeartbeats 1100000

variable {ι : ℕ → Type} [∀ L, Fintype (ι L)] {X : Type*}
  {w : Prob.Weights ι} {D : ℕ} {s : Sigma ι → ℝ} {I : X → ℝ}
  {q h : Sigma ι → X → ℕ → ℂ} {P : X → Prop}

def exceptional (P : X → Prop) (D : ℕ) (q h : Sigma ι → X → ℕ → ℂ)
    (y : Sigma ι) (x : X) : Prop :=
  P x ∧ Real.exp (-Real.sqrt y.1) < ‖Z (q y x) (h y x) 0 D-1‖ + ‖W (q y x) (h y x) 0 D-1‖

def discrepancy (P : X → Prop) (D : ℕ) (q : Sigma ι → X → ℕ → ℂ)
    (s : Sigma ι → ℝ) (I : X → ℝ) (ε : ℝ) (y : Sigma ι) (x : X) : Prop :=
  P x ∧ ε ≤ |(Real.log ‖q y x D‖ / s y - Real.log ‖q y x 1‖ / s y) - I x|

theorem exceptional_of_discrepancy {x : X} {ε : ℝ} (hε : 0 < ε)
    (hs : Tendsto s (Prob.large w) atTop)
    (ha : P x → Rate (Prob.large w) s (fun y => A (q y x) (h y x) 0 D / h y x 0) (I x)) :
    ∀ᶠ y in Prob.large w, discrepancy P D q s I ε y x → exceptional P D q h y x := by
  by_cases hp : P x
  · let l := Prob.large w ⊓ 𝓟 {y | ¬ exceptional P D q h y x}
    have hl : l ≤ Prob.large w := inf_le_left
    have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ((Prob.length w).mono_left hl)
    have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.comp ht))
    have hu : ∀ᶠ y in l, ¬ exceptional P D q h y x :=
      eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
    have hz : Tendsto (fun y => Z (q y x) (h y x) 0 D) l (𝓝 1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
      filter_upwards [hu] with y hy
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (not_lt.mp fun h => hy ⟨hp,h⟩)
    have hr := ((show Tendsto _ _ _ from ha hp).mono_left hl).sub
      ((hz.norm.log (by simp)).div_atTop (hs.mono_left hl))
    rw [sub_zero] at hr
    have hb : ∀ᶠ y in l, ¬ discrepancy P D q s I ε y x := by
      filter_upwards [hr.eventually (Metric.ball_mem_nhds _ hε),hz.eventually_ne one_ne_zero]
        with y hy hn
      rw [Real.dist_eq] at hy
      have hn' : A (q y x) (h y x) 0 D * q y x 1 ≠ 0 ∧ h y x 0 * q y x D ≠ 0 :=
        div_ne_zero_iff.mp hn
      obtain ⟨ha,h₁⟩ := mul_ne_zero_iff.mp hn'.1
      obtain ⟨hh,hD⟩ := mul_ne_zero_iff.mp hn'.2
      have heq : Real.log ‖A (q y x) (h y x) 0 D / h y x 0‖ / s y -
          Real.log ‖Z (q y x) (h y x) 0 D‖ / s y =
          Real.log ‖q y x D‖ / s y - Real.log ‖q y x 1‖ / s y := by
        rw [Z,Nat.zero_add,norm_div,norm_div,norm_mul,norm_mul,
          Real.log_div (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hh),
          Real.log_div (mul_ne_zero (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr h₁))
            (mul_ne_zero (norm_ne_zero_iff.mpr hh) (norm_ne_zero_iff.mpr hD)),
          Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr h₁),
          Real.log_mul (norm_ne_zero_iff.mpr hh) (norm_ne_zero_iff.mpr hD)]
        ring
      rw [heq] at hy
      exact fun h => hy.not_ge h.2
    exact (eventually_inf_principal.mp hb).mono fun _ hy => fun h => Classical.byContradiction fun hn => hy hn h
  exact Eventually.of_forall fun _ h => (hp h.1).elim

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem difference_average {ε : ℝ} (hε : 0 < ε)
    (hs : Tendsto s (Prob.large w) atTop)
    (ha : ∀ᵐ x ∂μ, P x → Rate (Prob.large w) s
      (fun y => A (q y x) (h y x) 0 D / h y x 0) (I x))
    (hme : ∀ y, MeasurableSet {x | exceptional P D q h y x})
    (hmd : ∀ y, MeasurableSet {x | discrepancy P D q s I ε y x})
    (he : Tendsto (fun L => ∫ x, Prob.event_probability w (exceptional P D q h) L x ∂μ)
      atTop (𝓝 0)) :
    Tendsto (fun L => ∫ x, Prob.event_probability w (discrepancy P D q s I ε) L x ∂μ)
      atTop (𝓝 0) :=
  Prob.integrated_except hme hmd he (ha.mono fun _ hx => exceptional_of_discrepancy hε hs hx)

#print axioms XXZ.StringsIX.Segment.exceptional_of_discrepancy
#print axioms XXZ.StringsIX.Segment.difference_average
end XXZ.StringsIX.Segment
end
