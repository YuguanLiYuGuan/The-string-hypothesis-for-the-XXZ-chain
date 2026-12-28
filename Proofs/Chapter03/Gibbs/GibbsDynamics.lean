import AnnalsGibbs.GibbsOrder
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Comparison at a cut, §3. Use Mathlib v4.36.0 (Apache 2.0),
Yury Kudryashov's norm_le_gronwallBound_of_norm_deriv_right_le
and the exponential derivative formulas of A. Dedecker and E. Wieser.
Both comparisons use imaginary-time evolution by the cut operator K. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs
open Product NormedSpace
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 900000

variable {n : ℕ} {C : ℝ}

def interaction (K H : Physical n) (u : ℝ) :=
  exp (u • (-K)) * (H - K) * exp (u • K)

def evolve (K H : Physical n) (u : ℝ) :=
  exp (u • (-K)) * exp (u • H)

theorem cancel_exp (K : Physical n) (u : ℝ) :
    exp (u • K) * exp (u • (-K)) = 1 := by
  let : NormedAlgebra ℚ (Physical n) := .restrictScalars ℚ ℂ _
  rw [smul_neg,← exp_add_of_commute (Commute.refl _).neg_right,add_neg_cancel,exp_zero]

theorem forward (K H : Physical n) (u : ℝ) :
    HasDerivAt (evolve K H) (interaction K H u * evolve K H u) u := by
  let : NormedAlgebra ℚ (Physical n) := .restrictScalars ℚ ℂ _
  have hd := (hasDerivAt_exp_smul_const (-K) u).mul (hasDerivAt_exp_smul_const' H u)
  unfold evolve interaction
  rw [Matrix.mul_assoc _ (exp (u • K)),← Matrix.mul_assoc (exp (u • K)),
    cancel_exp,Matrix.one_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc _ H,
    sub_eq_neg_add,← Matrix.neg_mul,← Matrix.mul_neg]
  exact hd

theorem backward (K H : Physical n) (u : ℝ) :
    HasDerivAt (evolve H K) (evolve H K u * (-interaction K H u)) u := by
  let : NormedAlgebra ℚ (Physical n) := .restrictScalars ℚ ℂ _
  have hd := (hasDerivAt_exp_smul_const (-H) u).mul (hasDerivAt_exp_smul_const' K u)
  unfold evolve interaction
  rw [Matrix.mul_neg,← Matrix.mul_assoc,← Matrix.mul_assoc, Matrix.mul_assoc _ (exp (u • K)),
    cancel_exp,Matrix.mul_one,Matrix.mul_sub,Matrix.sub_mul,neg_sub,Matrix.mul_assoc _ K,
    sub_eq_add_neg,add_comm,← Matrix.neg_mul,← Matrix.mul_neg]
  exact hd

theorem growth {f f' : ℝ → Physical n} (hf : ∀ u, HasDerivAt f (f' u) u)
    (h0 : f 0 = 1) (h : ∀ u ∈ Set.Ico (0:ℝ) (2:ℝ)⁻¹, ‖f' u‖ ≤ C * ‖f u‖) :
    ‖f (2:ℝ)⁻¹‖ ≤ Real.exp (C/2) := by
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le
    (a:=0) (b:=(2:ℝ)⁻¹) (δ:=1) (K:=C) (ε:=0) (f:=f) (f':=f')
    (fun u _ => (hf u).continuousAt.continuousWithinAt)
    (fun u _ => (hf u).hasDerivWithinAt) (by simp [h0])
    (fun u hu => by simpa only [add_zero] using h u hu)
    _ ⟨by norm_num,le_rfl⟩
  by_cases hC : C = 0
  · subst C; simpa [gronwallBound] using hg
  simpa [gronwallBound,hC,div_eq_mul_inv] using hg

theorem half_comparison (K H : Physical n)
    (h : ∀ u ∈ Set.Ico (0:ℝ) (2:ℝ)⁻¹, ‖interaction K H u‖ ≤ C) :
    ‖half (-K) * half H‖ ≤ Real.exp (C/2) ∧
      ‖half (-H) * half K‖ ≤ Real.exp (C/2) := by
  let : NormedAlgebra ℚ (Physical n) := .restrictScalars ℚ ℂ _
  constructor
  · apply growth (forward K H) (by simp [evolve])
    exact fun u hu => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (h u hu) (norm_nonneg _))
  · apply growth (backward K H) (by simp [evolve])
    intro u hu
    rw [mul_comm C]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (by rw [norm_neg];exact h u hu) (norm_nonneg _))

#print axioms cancel_exp
#print axioms forward
#print axioms backward
#print axioms growth
#print axioms half_comparison
end XXZ.AnnalsGibbs.Gibbs
end
