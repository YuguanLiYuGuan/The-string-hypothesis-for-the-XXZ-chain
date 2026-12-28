/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Source: https://github.com/or4nge19/MCMC/blob/581afc0b974c78d53eb2ac671cf6d28be2c35c69/MCMC/ToMathlib/Analysis/Convex/Cone/Dual.lean
Modified for Lean 4.36.0. See README.md for the changes and retained results.
-/
module

public import Mathlib.Analysis.Convex.Cone.Dual

@[expose] public section

namespace ProperCone

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  [Module ℝ E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] {C : ProperCone ℝ E}

/-- A nonzero point of a salient proper cone is seen by a functional nonnegative on the cone.
This is Farkas' lemma applied to `-x ∉ C`. -/
theorem exists_strongDual_pos_of_salient (hC : (C : ConvexCone ℝ E).Salient) {x : E}
    (hx : x ∈ C) (hx0 : x ≠ 0) : ∃ f : StrongDual ℝ E, (∀ y ∈ C, 0 ≤ f y) ∧ 0 < f x := by
  obtain ⟨f, hfC, hfx⟩ := C.hyperplane_separation_point (x₀ := -x) (hC x hx hx0)
  exact ⟨f, hfC, by simpa using hfx⟩

/-- **The dual of a salient cone separates points**: every `y ≠ 0` is seen by a functional
nonnegative on `C`. -/
theorem exists_strongDual_ne_zero_of_salient (hC : (C : ConvexCone ℝ E).Salient) {y : E}
    (hy : y ≠ 0) : ∃ f : StrongDual ℝ E, (∀ x ∈ C, 0 ≤ f x) ∧ f y ≠ 0 := by
  by_cases hyC : y ∈ C
  · obtain ⟨f, hfC, hfy⟩ := exists_strongDual_pos_of_salient hC hyC hy
    exact ⟨f, hfC, hfy.ne'⟩
  · obtain ⟨f, hfC, hfy⟩ := C.hyperplane_separation_point hyC
    exact ⟨f, hfC, hfy.ne⟩

end ProperCone
