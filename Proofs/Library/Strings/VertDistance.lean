import StringsIX.VertArea
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! An auxiliary test depending only on the measured samples.
It avoids assuming any measurability of the unknown limiting value.
A sample passes when more than half its law lies within the specified
distance. The law need not be independent at different observations. -/
noncomputable section
namespace XXZ.StringsIX.ProbIX
open Filter MeasureTheory
open scoped Topology Classical ENNReal
set_option maxHeartbeats 650000
variable {ι : ℕ → Type} [∀ L, Fintype (ι L)] (w : Prob.Weights ι)
  {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (F : Sigma ι → X → ℂ)

def outside (δ : ℝ) (y : Sigma ι) (x : X) :=
  1/2 ≤ Prob.event_probability w (fun j x => δ ≤ dist (F y x) (F j x)) y.1 x

theorem outside_measurable (h : ∀ y, Measurable (F y)) (δ : ℝ) (y : Sigma ι) :
    MeasurableSet {x | outside w F δ y x} :=
  measurableSet_le measurable_const (Prob.event_measurable w _
    (fun j => measurableSet_le measurable_const ((h y).dist (h j))) y.1)

omit [MeasurableSpace X] in
theorem outside_bound {δ : ℝ} (hδ : 0 < δ) {x : X} {a : ℂ}
    (h : Tendsto (fun y => F y x) (Prob.large w) (𝓝 a)) :
    ∀ᶠ L in atTop, ∀ i : ι L,
      let y : Sigma ι := ⟨L,i⟩
      (outside w F δ y x → δ/2 ≤ dist (F y x) a) ∧
      (¬ outside w F δ y x → dist (F y x) a < 2*δ) := by
  let S : Set (Sigma ι) := {y | dist (F y x) a < δ/2}
  have hh : Tendsto (Prob.fail w S) atTop (𝓝 0) :=
    h (Metric.ball_mem_nhds a (half_pos hδ))
  filter_upwards [hh.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)),
    w.total] with L hL ht i
  let y : Sigma ι := ⟨L,i⟩
  let C := fun j : Sigma ι => δ ≤ dist (F y x) (F j x)
  let W := Prob.event_probability w (fun j x => δ ≤ dist (F y x) (F j x)) L x
  change (1/2 ≤ W → _) ∧ (¬ 1/2 ≤ W → _)
  constructor
  · intro hW
    by_contra! hy
    have hw : W ≤ Prob.fail w S L := by
      apply Finset.sum_le_sum
      intro j _
      split
      next hj =>
        have hb : (⟨L,j⟩ : Sigma ι) ∉ S := by
          intro hs
          change dist (F ⟨L,j⟩ x) a < δ/2 at hs
          have hh' := dist_triangle_right (F y x) (F ⟨L,j⟩ x) a
          dsimp [y] at hh'
          change dist (F ⟨L,i⟩ x) a < δ/2 at hy
          dsimp [y] at hj
          linarith
        rw [ite_eq_right hb]
      next => split <;> first | exact le_rfl | exact w.pos _ _
    exact not_lt.mpr (hW.trans hw) hL
  · intro hW
    by_contra! hy
    have hw : (∑ j, w.p L j) ≤ W + Prob.fail w S L := by
      unfold W Prob.event_probability Prob.fail
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hs : (⟨L,j⟩ : Sigma ι) ∈ S
      · have hb : C ⟨L,j⟩ := by
          change dist (F ⟨L,j⟩ x) a < δ/2 at hs
          have hh' := dist_triangle (F y x) (F ⟨L,j⟩ x) a
          change 2*δ ≤ dist (F y x) a at hy
          dsimp [C]
          linarith
        rw [ite_eq_left hs,ite_eq_left hb,add_zero]
      rw [ite_eq_right hs]
      exact le_add_of_nonneg_left (by split <;> first | exact le_rfl | exact w.pos _ _)
    linarith

theorem outside_small (h : ∀ y, Measurable (F y))
    (ha : ∀ᵐ x ∂μ, ∃ a, Tendsto (fun y => F y x) (Prob.large w) (𝓝 a))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun y => μ {x | outside w F δ y x}) (Prob.large w) (𝓝 0) := by
  apply small_integral w (outside w F δ) (outside_measurable w F h δ)
  have hh : ∀ᵐ x ∂μ, Tendsto (fun L => Prob.event_probability w
      (outside w F δ) L x) atTop (𝓝 0) := by
    filter_upwards [ha] with x hx
    obtain ⟨a,ht⟩ := hx
    let S : Set (Sigma ι) := {y | ¬ outside w F δ y x}
    have hs : S ∈ Prob.large w := by
      filter_upwards [(Prob.length w).eventually (outside_bound w F hδ ht),
        ht (Metric.ball_mem_nhds a (half_pos hδ))] with y hy hz
      exact fun he => not_le.mpr (Metric.mem_ball.mp hz) ((hy y.2).1 he)
    refine (show Tendsto (Prob.fail w S) atTop (𝓝 0) from hs).congr' ?_
    filter_upwards with n
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases hh : outside w F δ ⟨n,i⟩ x <;> simp [S,hh]
  have hd := tendsto_integral_filter_of_dominated_convergence (μ:=μ)
    (F:=Prob.event_probability w (outside w F δ)) (f:=fun _ => 0) (fun _ => 1)
    (Eventually.of_forall fun n => (Prob.event_measurable w _
      (outside_measurable w F h δ) n).aestronglyMeasurable)
    ((Prob.event_bound w _).mono fun n hn => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hn x).1]
      exact (hn x).2) (integrable_const _) hh
  simpa only [integral_zero] using hd

#print axioms outside_bound
#print axioms outside_small
end XXZ.StringsIX.ProbIX
end
