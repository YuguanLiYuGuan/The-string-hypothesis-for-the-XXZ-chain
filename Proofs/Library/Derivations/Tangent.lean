import AFOPair
/-! Differentiate under the rapidity integral. Both T and H are fixed. -/
noncomputable section
open MeasureTheory Filter Set BoundedContinuousFunction
open scoped Classical Real Topology ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane.Direct

variable {α : ℝ} {J j : ℕ}

variable {B Z : ℝ → ℝ}

def tangent (α : ℝ) (j : ℕ) (B Z : ℝ → ℝ) (a y x : ℝ) :=
  let t := lE α (B y) (Z y) j x
  let u := deriv (fun r => lE α (B r) (Z r) j) y x
  (tot α (B a) (Z a) j).fn x *
    (qP α (Z y) j t * u + dz α (Z y) j t * deriv Z y) -
    (hole α (B a) (Z a) j).fn x * u

theorem cancel (h : Complete α J) (hj : 1 ≤ j) (hj' : j ≤ J)
    (B Z : ℝ → ℝ) (a : ℝ) :
    tangent α j B Z a a = fun x => response α (B a) (Z a) j x * deriv Z a := by
  funext x
  have hp := planeSol h.pos h.le_half (B a) (Z a)
  rw [← h.isLen.eq_len] at hp
  have he : (hole α (B a) (Z a) j).fn x =
      qP α (Z a) j (lE α (B a) (Z a) j x) * (tot α (B a) (Z a) j).fn x :=
    hp.hole j hj (by exact_mod_cast hj') x
  unfold tangent response
  dsimp only
  rw [he]
  ring

theorem diff_term (h : Complete α J) (hj : 1 ≤ j) (hj' : j ≤ J)
    (hb : ContDiff ℝ 1 B) (hz : ContDiff ℝ 1 Z) (a y x : ℝ) :
    HasDerivAt (fun r => term α (B a) (Z a) j (B r) (Z r) x) (tangent α j B Z a y x) y := by
  have hl := (evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt y
    (((rowC1 h hj hj' hb hz).differentiable one_ne_zero y).hasDerivAt)
  have hh := chain α hj ((hz.differentiable one_ne_zero y).hasDerivAt) hl
  simp only [term, hE_apply α _ _ hj]
  exact (hh.const_mul _).sub (hl.const_mul _)

theorem majorant (h : Complete α J) (hj : 1 ≤ j) (hj' : j ≤ J)
    (hb : ContDiff ℝ 1 B) (hz : ContDiff ℝ 1 Z) (a : ℝ) :
    ∃ m : ℝ → ℝ, Integrable m ∧ ∀ x, ∀ y ∈ Metric.closedBall a 1,
      ‖tangent α j B Z a y x‖ ≤ m x := by
  let D := deriv fun r => lE α (B r) (Z r) j
  obtain ⟨A,hA⟩ := (isCompact_closedBall a 1).exists_bound_of_continuousOn
    ((rowC1 h hj hj' hb hz).continuous_deriv le_rfl).continuousOn
  obtain ⟨C,hC⟩ := (isCompact_closedBall a 1).exists_bound_of_continuousOn
    (hz.continuous_deriv le_rfl).continuousOn
  let s := (((row α j).u + (row α j).v : ℕ) : ℝ) / 2
  refine ⟨_, (((tot α (B a) (Z a) j).integrable.norm.mul_const (2*A+s*C)).add
    ((hole α (B a) (Z a) j).integrable.norm.mul_const A)), ?_⟩
  intro x y hy
  have hd : ‖D y x‖ ≤ A := ((D y).norm_coe_le_norm x).trans (hA y hy)
  have hq (t : ℝ) : ‖qP α (Z y) j t‖ ≤ 2 := by
    rw [Real.norm_of_nonneg (qP_nonneg _ _ _ _)]
    exact qP_le_two _ _ hj _
  unfold tangent
  dsimp only
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul (hq _) hd (norm_nonneg _) (by norm_num)
    · rw [norm_mul, Real.norm_eq_abs (dz _ _ _ _)]
      exact mul_le_mul (dz_bound _ _ _ _) (hC y hy) (norm_nonneg _) (by positivity)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hd (norm_nonneg _)

theorem row_integral (h : Complete α J) (hj : 1 ≤ j) (hj' : j ≤ J)
    (hb : ContDiff ℝ 1 B) (hz : ContDiff ℝ 1 Z) (a : ℝ) :
    HasDerivAt (fun y => ∫ x, term α (B a) (Z a) j (B y) (Z y) x)
      ((∫ x, response α (B a) (Z a) j x) * deriv Z a) a := by
  obtain ⟨m,mi,hm⟩ := majorant h hj hj' hb hz a
  have he := cancel h hj hj' B Z a
  have hi : Integrable (tangent α j B Z a a) := by
    rw [he]; exact (response_int h _ _ hj hj').mul_const _
  have e := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y => term α (B a) (Z a) j (B y) (Z y)) (F' := tangent α j B Z a)
    (μ := volume) (Metric.closedBall_mem_nhds a zero_lt_one)
    (Eventually.of_forall fun y => (int_term h _ _ (B y) (Z y) j).aestronglyMeasurable)
    (int_term h _ _ _ _ j) hi.aestronglyMeasurable (Eventually.of_forall hm) mi
    (Eventually.of_forall fun x y _ => diff_term h hj hj' hb hz a y x)).2
  rw [he, integral_mul_const] at e
  exact e

#print axioms cancel
#print axioms row_integral
end XXZ.AnnalsGibbs.TBA.Plane.Direct
