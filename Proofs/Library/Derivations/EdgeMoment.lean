import AnnalsGibbs.ClaudeTBACauchyPl

/-! Polynomial weights at the edges of the strip in 08_easyplane.tex. -/
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped Topology Real ContDiff
namespace XXZ.AnnalsGibbs.TBA.Smooth.Edge
open Plane


theorem moment_ft {f : ℝ → ℝ} (hf : SI f) (n : ℕ) :
    Integrable fun κ : ℝ => |κ| ^ n * ‖ft f κ‖ := by
  induction n generalizing f with
  | zero => simpa using (ft_integrable hf).norm
  | succ n ih =>
    have h' : SI (deriv f) := by
      intro m
      obtain ⟨_,g,hg,hg'⟩ := hf (m+1)
      rwa [show deriv f = g from funext fun x => (hg x).deriv]
    obtain ⟨h₀,g,hg,_⟩ := hf 1
    have hd : ∀ x, HasDerivAt f (deriv f x) x := fun x => (hg x).differentiableAt.hasDerivAt
    refine (ih h').congr (Eventually.of_forall fun κ => ?_)
    dsimp only
    rw [ft_deriv hd h₀.int (Sm.base (h' 0)).int, norm_mul, norm_neg, norm_mul, norm_I,
      norm_real, Real.norm_eq_abs, mul_one, pow_succ, mul_assoc]

theorem moment_sech {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Integrable fun κ : ℝ => |κ| ^ n * sech c κ := by
  induction n generalizing c with
  | zero => simpa using integrable_sech hc
  | succ n ih =>
    have hh : 0 < c / 2 := half_pos hc
    have hcont : Continuous (fun κ : ℝ => |κ| ^ (n+1) * sech c κ) :=
      (continuous_id'.abs.pow _).mul (continuous_sech _)
    refine ((ih hh).const_mul (2 / (c / 2))).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun κ => ?_)
    have hκ : |κ| ≤ 2 / (c / 2) * Real.cosh (c / 2 * κ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hh]
      have he := exp_le_cosh (κ := |κ|) (y := c / 2) (b := c / 2) (by rw [abs_of_pos hh])
      rw [← Real.cosh_abs (c / 2 * κ), abs_mul, abs_of_pos hh]
      linarith [Real.add_one_le_exp (|κ| * (c / 2))]
    have hsq : Real.cosh (c / 2 * κ) ^ 2 ≤ Real.cosh (c * κ) := by
      rw [show c * κ = 2 * (c / 2 * κ) by ring, Real.cosh_two_mul]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have hcomp : |κ| * sech c κ ≤ 2 / (c / 2) * sech (c / 2) κ := by
      unfold sech
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]
      calc _ ≤ 2 / (c / 2) * Real.cosh (c / 2 * κ) * Real.cosh (c / 2 * κ) :=
            mul_le_mul_of_nonneg_right hκ (Real.cosh_pos _).le
        _ = 2 / (c / 2) * Real.cosh (c / 2 * κ) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sech_pos _ _).le), pow_succ,
      mul_assoc, mul_left_comm (2 / (c / 2))]
    exact mul_le_mul_of_nonneg_left hcomp (by positivity)

#print axioms moment_ft
#print axioms moment_sech
end XXZ.AnnalsGibbs.TBA.Smooth.Edge
end
