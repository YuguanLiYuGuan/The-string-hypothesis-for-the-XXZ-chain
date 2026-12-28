import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecificLimits.Basic

/-! Joint complex differentiability of a limit with geometrically small
increments. On each smaller ball, Schwarz's lemma bounds the full Fréchet
derivative of every increment. We use Mathlib4 v4.36.0 (Apache 2.0),
Complex.norm_fderiv_le_div_of_mapsTo_ball and
hasFDerivAt_tsum_of_isPreconnected. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original
open Filter Metric
open scoped Topology

theorem joint_series {x : ℂ × ℂ} {r : ℝ} (hr : 0 < r)
    {f : ℕ → ℂ × ℂ → ℂ} {B q : ℝ} (hB : 0 ≤ B) (hq : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ n, DifferentiableOn ℂ (f n) (ball x r))
    (hg : ∀ n y, y ∈ ball x r → ‖f (n+1) y - f n y‖ ≤ B * q^n) :
    ∃ g : ℂ × ℂ → ℂ, DifferentiableOn ℂ g (ball x r) ∧
      ∀ y ∈ ball x r, Tendsto (fun n => f n y) atTop (𝓝 (g y)) ∧
        ‖g y - f 0 y‖ ≤ B / (1-q) := by
  lift B to NNReal using hB
  let u := fun n y => f (n+1) y - f n y
  have hu (n : ℕ) : DifferentiableOn ℂ (u n) (ball x r) := (h (n+1)).sub (h n)
  have hgeom := (hasSum_geometric_of_lt_one hq hq1).mul_left (B : ℝ)
  have hs (y : ℂ × ℂ) (hy : y ∈ ball x r) : Summable fun n => u n y :=
    .of_norm_bounded hgeom.summable fun n => hg n y hy
  refine ⟨fun y => (∑' n, u n y) + f 0 y, DifferentiableOn.add ?_ (h 0), ?_⟩
  · intro y hy
    let R := (dist y x + r) / 2
    have hR : 0 < R := by unfold R; positivity
    have hyR : y ∈ ball x R := by rw [mem_ball] at hy ⊢; unfold R; linarith
    have hRr : R < r := by rw [mem_ball] at hy; unfold R; linarith
    have hd (n : ℕ) (z : ℂ × ℂ) (hz : z ∈ ball x R) :
        HasFDerivAt (u n) (fderiv ℂ (u n) z) z :=
      ((hu n).differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hRr.le hz))).hasFDerivAt
    have hb (n : ℕ) (z : ℂ × ℂ) (hz : z ∈ ball x R) :
        ‖fderiv ℂ (u n) z‖ ≤ ((B : ℝ) * q^n + B * q^n) / (r-R) := by
      have hi : ball z (r-R) ⊆ ball x r := ball_subset_ball' (by
        rw [mem_ball] at hz
        linarith)
      apply Complex.norm_fderiv_le_div_of_mapsTo_ball ((hu n).mono hi) _ (sub_pos.mpr hRr)
      intro w hw
      rw [mem_closedBall, dist_eq_norm]
      exact (norm_sub_le _ _).trans (add_le_add (hg n w (hi hw))
        (hg n z (ball_subset_ball hRr.le hz)))
    exact (hasFDerivAt_tsum_of_isPreconnected
      ((hgeom.summable.add hgeom.summable).div_const (r-R)) isOpen_ball
      (convex_ball x R).isPreconnected hd hb (mem_ball_self hR)
      (hs x (mem_ball_self hr)) hyR).differentiableAt.differentiableWithinAt
  · intro y hy
    have ht := (hs y hy).hasSum
    constructor
    · refine (ht.tendsto_sum_nat.add_const (f 0 y)).congr' (Eventually.of_forall fun n => ?_)
      exact (congrArg (· + f 0 y) (Finset.sum_range_sub (fun j => f j y) n)).trans
        (sub_add_cancel _ _)
    · rw [add_sub_cancel_right, div_eq_mul_inv]
      exact ht.norm_le_of_bounded hgeom fun n => hg n y hy

end XXZ.AnnalsGibbs.Original
