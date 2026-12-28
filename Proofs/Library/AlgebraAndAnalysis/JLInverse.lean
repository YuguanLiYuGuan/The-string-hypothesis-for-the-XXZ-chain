import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Quantitative continuation of a simple inverse image for Appendix A of the frozen
93B paper (alg_bounds.tex, lines 656–664).  The application must still supply
the specific derivative and variation bounds for the polynomial map.

The proof uses the mean value inequality and the explicit closed-ball theorem in
leanprover-community/mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842
(Apache-2.0), in particular Mathlib/Analysis/Calculus/InverseFunctionTheorem/
ApproximatesLinearOn.lean by Yury Kudryashov and Sébastien Gouëzel.
Compare XXZ.Step65.Orbits.inverse_disk in PhaseFourDetOrbitInverse.lean.
Here the radius is independent of the bound and dimension zero is included.
-/

noncomputable section

namespace XXZ.Paper93B.JL

open Metric Set
open scoped NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {F : E → E} {x : E} {r B : ℝ}

/-- The derivative remains invertible throughout the original closed ball. -/
theorem derivative_bijective
    (hB : 1 ≤ B) (hl : ∀ v, ‖v‖ ≤ B * ‖fderiv ℂ F x v‖)
    (hd : ∀ y, ‖y - x‖ ≤ r → ∀ v,
      ‖fderiv ℂ F y v - fderiv ℂ F x v‖ ≤ (1 / (4 * B)) * ‖v‖)
    {y : E} (hy : ‖y - x‖ ≤ r) :
    Function.Bijective (fderiv ℂ F y) := by
  have hpos : 0 < B := by linarith
  have hi : Function.Injective (fderiv ℂ F y) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have he := hd y hy v
    rw [hv, zero_sub, norm_neg] at he
    have h := (hl v).trans (mul_le_mul_of_nonneg_left he hpos.le)
    rw [show B * (1 / (4 * B) * ‖v‖) = ‖v‖ / 4 by field_simp] at h
    exact norm_le_zero_iff.mp (by linarith)
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℂ F y).toLinearMap) rfl).mp hi⟩

/-- A single analytic inverse branch on a neighbourhood of the closed target
ball. The larger closed source ball retains injectivity, so the branch is unique
among all inverse images in that ball. -/
theorem inverse_branch
    (hf : ∀ p, AnalyticAt ℂ F p) (hr : 0 < r) (hB : 1 ≤ B)
    (hx : Function.Bijective (fderiv ℂ F x))
    (hl : ∀ v, ‖v‖ ≤ B * ‖fderiv ℂ F x v‖)
    (hd : ∀ y, ‖y - x‖ ≤ r → ∀ v,
      ‖fderiv ℂ F y v - fderiv ℂ F x v‖ ≤ (1 / (4 * B)) * ‖v‖) :
    Set.InjOn F (closedBall x r) ∧
      ∃ g : E → E, g (F x) = x ∧ ∀ z, ‖z - F x‖ ≤ r / (16 * B) →
        ‖g z - x‖ ≤ r / 4 ∧ F (g z) = z ∧ Function.Bijective (fderiv ℂ F (g z)) ∧
        AnalyticAt ℂ g z := by
  have hpos : 0 < B := by linarith
  rcases subsingleton_or_nontrivial E with h | h
  · refine ⟨fun _ _ _ _ _ => Subsingleton.elim _ _, fun _ => x, rfl, fun z _ => ?_⟩
    exact ⟨by simpa using (show (0:ℝ) ≤ r / 4 by positivity), Subsingleton.elim _ _,
      hx, analyticAt_const⟩
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let e : E ≃L[ℂ] E :=
    (LinearEquiv.ofBijective (fderiv ℂ F x).toLinearMap hx).toContinuousLinearEquiv
  have he : ‖e.symm.toContinuousLinearMap‖ ≤ B := by
    apply ContinuousLinearMap.opNorm_le_bound _ hpos.le
    intro v
    have hv := hl (e.symm v)
    change ‖e.symm v‖ ≤ B * ‖e (e.symm v)‖ at hv
    rwa [e.apply_symm_apply] at hv
  let c : ℝ≥0 := ⟨1 / (4 * B), by positivity⟩
  have hc : c < ‖e.symm.toContinuousLinearMap‖₊⁻¹ := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_inv]
    change 1 / (4 * B) < ‖e.symm.toContinuousLinearMap‖⁻¹
    rw [one_div]
    exact (inv_lt_inv₀ (by positivity) e.norm_symm_pos).mpr (by linarith)
  have ha : ApproximatesLinearOn F e.toContinuousLinearMap (closedBall x r) c := by
    intro p hp q hq
    apply (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le'
      (fun u _ => (hf u).differentiableAt) _ hq hp
    intro y hy
    apply ContinuousLinearMap.opNorm_le_bound _ c.2
    exact hd y (by rwa [← dist_eq_norm])
  have hsub : closedBall x (r / 4) ⊆ ball x r := closedBall_subset_ball (by linarith)
  have hs : closedBall x (r / 4) ⊆ closedBall x r := hsub.trans ball_subset_closedBall
  have ho := ha.mono_set (ball_subset_closedBall (x := x) (ε := r))
  let u := ho.toOpenPartialHomeomorph F (ball x r) (Or.inr hc) isOpen_ball
  refine ⟨ha.injOn (Or.inr hc), u.symm, u.left_inv (mem_ball_self hr), ?_⟩
  intro z hz
  have him : z ∈ F '' closedBall x (r / 4) := by
    apply ha.surjOn_closedBall_of_nonlinearRightInverse e.toNonlinearRightInverse
      (by positivity) hs
    rw [mem_closedBall, dist_eq_norm]
    apply hz.trans
    change r / (16 * B) ≤ (‖e.symm.toContinuousLinearMap‖⁻¹ - 1 / (4 * B)) * (r / 4)
    calc
      _ ≤ (B⁻¹ - 1 / (4 * B)) * (r / 4) := by field_simp; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (sub_le_sub_right ((inv_le_inv₀ hpos e.norm_symm_pos).mpr he) _) (by positivity)
  have ht : z ∈ u.target := Set.image_mono hsub him
  have hu : ‖u.symm z - x‖ ≤ r / 4 := by
    obtain ⟨y, hy, rfl⟩ := him
    change ‖u.symm (u y) - x‖ ≤ r / 4
    rw [u.left_inv (hsub hy), ← dist_eq_norm]
    exact hy
  have hi := derivative_bijective hB hl hd (y := u.symm z) (by linarith)
  let i : E ≃L[ℂ] E :=
    (LinearEquiv.ofBijective (fderiv ℂ F (u.symm z)).toLinearMap hi).toContinuousLinearEquiv
  exact ⟨hu, u.right_inv ht, hi, u.analyticAt_symm (i := i) ht (hf _) rfl⟩

/-- Pointwise consequence on the open target ball. -/
theorem inverse_ball
    (hf : ∀ p, AnalyticAt ℂ F p) (hr : 0 < r) (hB : 1 ≤ B)
    (hx : Function.Bijective (fderiv ℂ F x))
    (hl : ∀ v, ‖v‖ ≤ B * ‖fderiv ℂ F x v‖)
    (hd : ∀ y, ‖y - x‖ ≤ r → ∀ v,
      ‖fderiv ℂ F y v - fderiv ℂ F x v‖ ≤ (1 / (4 * B)) * ‖v‖) :
    Set.InjOn F (closedBall x r) ∧ ∀ z, ‖z - F x‖ < r / (16 * B) →
      ∃ y, ‖y - x‖ ≤ r / 4 ∧ F y = z ∧ Function.Bijective (fderiv ℂ F y) := by
  obtain ⟨hi, g, _, hg⟩ := inverse_branch hf hr hB hx hl hd
  refine ⟨hi, fun z hz => ?_⟩
  obtain ⟨hy, he, hb, _⟩ := hg z hz.le
  exact ⟨g z, hy, he, hb⟩

end XXZ.Paper93B.JL
