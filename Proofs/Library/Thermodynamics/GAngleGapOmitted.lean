import XXZ.PhaseFourGAngleWindowLargest

/-! Step 70, step70_det.md §5.1. Control of the absolute normalized
logarithm for any one omitted root. Approximate its real coordinate
by a finite net and use weak convergence for a bounded continuous
truncation centered at each point of this net. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Angles

def clippedSingularity (η y x : ℝ) := max (-log (max η |x-y|)) 0

variable {η x y C α : ℝ}

theorem clippedSingularity_nonneg (η y x : ℝ) : 0 ≤ clippedSingularity η y x :=
  le_max_right _ _

theorem clippedSingularity_continuous (hη : 0 < η) (y : ℝ) :
    Continuous (clippedSingularity η y) := by
  have h : Continuous (fun x => max η |x-y|) := by fun_prop
  exact (h.log fun x => (hη.trans_le (le_max_left _ _)).ne').neg.max continuous_const

theorem clippedSingularity_bounded (hη : 0 < η) (y : ℝ) :
    ∃ g : ℝ →ᵇ ℝ, ∀ x, g x = clippedSingularity η y x := by
  let f : C(ℝ,ℝ) := ⟨_,clippedSingularity_continuous hη y⟩
  have hn (x : ℝ) : 0 ≤ f x := clippedSingularity_nonneg _ _ _
  have hb (x : ℝ) : f x ≤ max (-log η) 0 :=
    max_le_max (neg_le_neg (log_le_log hη (le_max_left _ _))) le_rfl
  have hd (x z : ℝ) : dist (f x) (f z) ≤ max (-log η) 0 := by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hn x,hn z,hb x,hb z]
  exact ⟨BoundedContinuousFunction.mkOfBound f _ hd,fun _ => rfl⟩

theorem clippedSingularity_le (η y : ℝ) :
    ∀ᵐ x : ℝ, clippedSingularity η y x ≤ logMinus (x-y) := by
  have hn : ∀ᵐ x : ℝ, x ≠ y := ae_iff.mpr (by simp)
  filter_upwards [hn] with x hx
  exact max_le_max (neg_le_neg
    (log_le_log (abs_pos.mpr (sub_ne_zero.mpr hx)) (le_max_right _ _))) le_rfl

def singularityIntegral := ∫ x, logMinus x

theorem singularityIntegral_nonneg : 0 ≤ singularityIntegral :=
  integral_nonneg logMinus_nonneg

theorem DetRow.Bounded.clipped_data {r : DetRow} (h : r.Bounded C)
    (hC : 0 ≤ C) (hη : 0 < η) (y : ℝ) :
    Integrable (clippedSingularity η y) r.positive ∧
    (∫ x, clippedSingularity η y x ∂r.positive) ≤ C*r.mass * singularityIntegral := by
  have hm := (clippedSingularity_continuous hη y).measurable
  have hp := h.mass_nonneg
  have h0 : 0 ≤ C*r.mass := by positivity
  have hi : Integrable (fun x => logMinus (x-y)) := logMinus_integrable.comp_sub_right y
  have hb := hi.restrict (s:=Ioi 0) |>.const_mul (C*r.mass)
  have hd : ∀ᵐ x ∂positiveAxis,
      ‖r.density x * clippedSingularity η y x‖ ≤ C*r.mass*logMinus (x-y) := by
    filter_upwards [ae_restrict_of_ae (s:=Ioi (0:ℝ)) (clippedSingularity_le η y)] with x hx
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (clippedSingularity_nonneg _ _ _)]
    have hu := (h.estimate x).trans (mul_le_of_le_one_right h0
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x))))
    exact mul_le_mul hu hx (clippedSingularity_nonneg _ _ _) h0
  constructor
  · rw [DetRow.positive,integrable_withDensity_iff_integrable_smul' h.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine (hb.mono' (h.measurable.mul hm).aestronglyMeasurable hd).congr
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply,smul_eq_mul,ENNReal.toReal_ofReal (h.nonnegative x)]
  · rw [h.integral_positive]
    have h1 := norm_integral_le_of_norm_le hb hd
    rw [Real.norm_eq_abs,integral_const_mul] at h1
    have h2 : (∫ x, logMinus (x-y) ∂positiveAxis) ≤ singularityIntegral := by
      have h3 := integral_mono_measure (Measure.restrict_le_self (s:=Ioi 0))
        (Eventually.of_forall fun x => logMinus_nonneg (x-y)) hi
      rw [integral_sub_right_eq_self (μ:=volume) logMinus y] at h3
      exact h3
    exact ((le_abs_self _).trans h1).trans (mul_le_mul_of_nonneg_left h2 h0)

theorem prefix_clipped {k : ℕ} (hα : α ∈ Ioo (0:ℝ) 1)
    (h : ∀ j, (ordinaryRow α j).Bounded C) (hC : 0 ≤ C) (hη : 0 < η) (y : ℝ)
    (τ : ℕ → Measure ℝ) (hτ : ∀ j < k, τ j ≤ (ordinaryRow α j).positive) :
    (∑ j ∈ Finset.range k, (ordinaryRow α j).len * ∫ x, clippedSingularity η y x ∂(τ j)) ≤
      2*C*singularityIntegral := by
  have hu (j : ℕ) (hj : j ∈ Finset.range k) :
      (ordinaryRow α j).len * (∫ x, clippedSingularity η y x ∂(τ j)) ≤
      rowMass α j * (C*singularityIntegral) := by
    obtain ⟨hi,hb⟩ := (h j).clipped_data hC hη y
    have hl := integral_mono_measure (hτ j (Finset.mem_range.mp hj))
      (Eventually.of_forall fun x => clippedSingularity_nonneg η y x) hi
    rw [← ordinaryRow_weight,DetRow.weight]
    exact (mul_le_mul_of_nonneg_left (hl.trans hb) (Nat.cast_nonneg _)).trans_eq (by ring)
  refine (Finset.sum_le_sum hu).trans ?_
  rw [← Finset.sum_mul,mass_used hα,mul_assoc 2]
  have hr : 0 ≤ (state α k).remainder := by unfold Pair.remainder remainingMass; positivity
  exact mul_le_mul_of_nonneg_right (sub_le_self _ hr) (mul_nonneg hC singularityIntegral_nonneg)

end XXZ.Step70.Angles
end

namespace XXZ.Step70.Angles
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology BoundedContinuousFunction

variable {x y a ε d M α C : ℝ}

theorem clipped_bound (hε : 0 < ε) (hd : 0 < d) (h : |x-a|^2/4 ≤ d)
    (hy : |x-y| ≤ |x-a|+√ε) :
    logMinus d ≤ log 9 + 2*clippedSingularity (√ε) y x + logCut ε d := by
  let D := max ε d
  have hp : 0 < D := hd.trans_le (le_max_right _ _)
  have hD : d ≤ D := le_max_right _ _
  have hE : ε ≤ D := le_max_left _ _
  have ha : |x-a| ≤ 2*√D := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_sqrt hp.le]
  have he := sqrt_le_sqrt hE
  have hu : max (√ε) |x-y| ≤ 3*√D := max_le (by linarith [sqrt_nonneg D]) (by linarith)
  have hv : (max (√ε) |x-y|)^2 ≤ 9*D := by
    refine (pow_le_pow_left₀ (by positivity) hu 2).trans_eq ?_
    rw [mul_pow,sq_sqrt hp.le]
    norm_num
  have ht := log_le_log (by positivity) hv
  rw [log_mul (by norm_num) hp.ne', log_pow, Nat.cast_ofNat] at ht
  have hz : log D ≤ log d + logCut ε d := by
    rw [logCut,log_div hε.ne' hd.ne']
    rcases le_total ε d with he|he
    · rw [show D = d from max_eq_right he]
      exact le_add_of_nonneg_right (le_max_right _ _)
    · rw [show D = ε from max_eq_left he]
      linarith [le_max_left (log ε-log d) 0]
  rw [logMinus,abs_of_pos hd]
  refine max_le ?_ (add_nonneg (add_nonneg (log_nonneg (by norm_num))
    (mul_nonneg (by norm_num) (clippedSingularity_nonneg _ _ _))) (le_max_right _ _))
  have hw : -log (max (√ε) |x-y|) ≤ clippedSingularity (√ε) y x := le_max_left _ _
  linarith

theorem real_centers_net (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ Y : Set ℝ, Y.Finite ∧ ∀ a : ℝ, 0 ≤ a →
      ∃ y ∈ Y, ∀ x : ℝ, x ≤ M → |x-y| ≤ |x-a|+√ε := by
  obtain ⟨Y,_,hf,hc⟩ := finite_cover_balls_of_compact
    (show IsCompact (Icc (0:ℝ) M) from isCompact_Icc) (sqrt_pos.mpr hε)
  refine ⟨Y,hf,fun a ha => ?_⟩
  obtain ⟨y,hy,hb⟩ := mem_iUnion₂.mp (hc (show min a M ∈ Icc (0:ℝ) M from
    ⟨le_min ha hM,min_le_right _ _⟩))
  rw [Metric.mem_ball,Real.dist_eq] at hb
  refine ⟨y,hy,fun x hx => (abs_sub_le _ (min a M) _).trans (add_le_add ?_ hb.le)⟩
  rcases le_total a M with hu|hu
  · rw [min_eq_left hu]
  · rw [min_eq_right hu, abs_of_nonpos (sub_nonpos.mpr hx),
      abs_of_nonpos (sub_nonpos.mpr (hx.trans hu))]
    linarith

variable {k : ℕ} {l : ℝ} {τ : ℕ → Measure ℝ} {J : ℕ → Type*}
    {I : ∀ n, Finset (J n)} {X : ∀ n, J n → ℝ}

theorem WindowCenters.clipped_bound (h : WindowCenters α k l M τ I X)
    (hα : α ∈ Ioo (0:ℝ) 1) (hC : 0 ≤ C) (hρ : ∀ j, (ordinaryRow α j).Bounded C)
    (hε : 0 < ε) (y : ℝ) :
    ∀ᶠ n in atTop, (∑ i ∈ I n, clippedSingularity ε y (X n i))/n
      < 2*C*singularityIntegral + 1 := by
  obtain ⟨g,hg⟩ := clippedSingularity_bounded hε y
  have hv := h.weak g
  simp_rw [hg] at hv
  exact hv.eventually_lt_const (lt_add_of_le_of_pos
    (prefix_clipped hα hρ hC hε y τ h.dominated) one_pos)

end
end XXZ.Step70.Angles
