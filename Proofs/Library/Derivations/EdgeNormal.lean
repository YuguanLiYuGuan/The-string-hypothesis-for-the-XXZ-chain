import AFOEdgeClosed
import AFOEdgeEstimate
import AnnalsGibbs.ClaudeTBALimRes
import AnnalsGibbs.ClaudeTBAGapC7

/-! The multiplier in 08_easyplane.tex has all the moments required
on the full closed strip. This works for either type of table. -/
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped Topology Real ContDiff
namespace XXZ.AnnalsGibbs.TBA.Smooth.Edge
open Plane


variable {α : ℝ} {j : ℕ} (ha : 0 < α) (hh : α ≤ 1/2) (b z : ℝ)
    (hj : 1 ≤ j) (hJ : (j:ℕ∞) ≤ len α)
include ha hh hj hJ

theorem all_moments (n : ℕ) :
    Decay (π * (row α j).c) (weighted (XS α b z j) n) := by
  have hL := isLen_len ha hh
  have hk := (solution_si ha hh b z hj hJ).2.1
  have hc : Continuous (XS α b z j) := by
    obtain ⟨h,e⟩ := (fX_ft ha hh b z hj hJ).2
    rw [← e]
    exact ft_cont h.int
  have hw : Continuous (weighted (XS α b z j) n) := hc.mul (by fun_prop)
  have hi := upper_int hL hj hJ (H := fun i => (hole α b z i).fn) hk n
  refine ⟨hw.aestronglyMeasurable, hi.mono' ?_ (Eventually.of_forall fun κ => ?_)⟩
  · exact (Continuous.mul (by fun_prop) hw.norm).aestronglyMeasurable
  · have h := pointwise hL hj hJ (H := fun i => (hole α b z i).fn) (fun i _ _ => hole_ci α b z i) κ
    rw [norm_mul, norm_norm, Real.norm_of_nonneg (Real.cosh_pos _).le, weighted, norm_mul, norm_pow,
      norm_neg, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, mul_comm ‖XS _ _ _ _ _‖,
      mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (by positivity)

theorem normal_smooth :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => π * (mulC (XS α b z j) p.2 p.1).re)
      {p | |p.2| ≤ π * (row α j).c} := by
  have hc := mul_pos Real.pi_pos ((isLen_len ha hh).c_pos hj hJ)
  have h := mulC_smooth hc (all_moments ha hh b z hj hJ)
  exact contDiffOn_const.mul (reCLM.contDiff.comp_contDiffOn h)

theorem normal_both (x : ℝ) :
    let w := π * (row α j).c
    let Φ := XS α b z j
    HasDerivWithinAt (Ang.Jf Φ x) (π * (mulC Φ w x).re) (Iic w) w ∧
      HasDerivWithinAt (Ang.Jf Φ x) (π * (mulC Φ (-w) x).re) (Ici (-w)) (-w) := by
  intro w Φ
  have h : Decay w Φ := by
    have e : weighted Φ 0 = Φ := funext fun κ => by simp [weighted]
    rw [← e]
    exact all_moments ha hh b z hj hJ 0
  have hc := mul_pos Real.pi_pos ((isLen_len ha hh).c_pos hj hJ)
  have hd := Ang.Jf_edge h hc x
  rw [Ang.mulC_neg]
  exact ⟨hd, Ang.odd_edge (Ang.Jf_odd Φ x) hd⟩

#print axioms all_moments
#print axioms normal_smooth
#print axioms normal_both
end XXZ.AnnalsGibbs.TBA.Smooth.Edge
end
