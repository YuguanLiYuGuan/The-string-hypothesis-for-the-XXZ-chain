/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Source: https://github.com/or4nge19/MCMC/blob/581afc0b974c78d53eb2ac671cf6d28be2c35c69/MCMC/ToMathlib/Analysis/Normed/Operator/KreinRutman/Basic.lean
Modified for Lean 4.36.0. See README.md for the changes and retained results.
-/
module

public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import KR.Dual
public import KR.Resolvent

@[expose] public section

open Filter Metric Set Topology

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E}
  {t : ℝ}

/-- The Neumann series of `(t - T)⁻¹ x`, read through a functional. -/
theorem hasSum_apply_resolvent (ht : gelfandRadius T < t) (f : StrongDual ℝ E) (x : E) :
    HasSum (fun n : ℕ ↦ (t ^ (n + 1))⁻¹ * f ((T ^ n) x)) (f (resolvent T t x)) := by
  have ht' : gelfandRadius T < ‖t‖ := ht.trans_le (Real.le_norm_self t)
  simpa using ((hasSum_resolvent_of_gelfandRadius_lt ht').mapL
    (ContinuousLinearMap.apply ℝ E x)).mapL f

/-- `(t - T) (t - T)⁻¹ x = x` beyond the Gelfand radius. -/
theorem smul_resolvent_apply_sub (ht : gelfandRadius T < t) (x : E) :
    t • resolvent T t x - T (resolvent T t x) = x := by
  have ht' : gelfandRadius T < ‖t‖ := ht.trans_le (Real.le_norm_self t)
  simpa [Algebra.algebraMap_eq_smul_one, sub_mul] using
    congr($(algebraMap_sub_mul_resolvent_of_gelfandRadius_lt ht') x)

end ContinuousLinearMap

namespace ProperCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A convergent series of points of a proper cone sums into the cone. -/
theorem hasSum_mem (C : ProperCone ℝ E) {f : ℕ → E} {x : E} (hf : HasSum f x)
    (hfC : ∀ n, f n ∈ C) : x ∈ C :=
  C.isClosed.mem_of_tendsto hf.tendsto_sum_nat (.of_forall fun _ ↦ C.sum_mem fun n _ ↦ hfC n)

section Complete

variable [CompleteSpace E] {T : E →L[ℝ] E} {t s : ℝ}

/-- **Positivity of the resolvent**: for `T` preserving a proper cone `C` and real
`t > gelfandRadius T`, the resolvent `(t - T)⁻¹ = ∑ t⁻ⁿ⁻¹ Tⁿ` preserves `C`. -/
theorem mapsTo_resolvent (C : ProperCone ℝ E) (hT : MapsTo T C C) (ht : gelfandRadius T < t) :
    MapsTo (resolvent T t : E →L[ℝ] E) C C := fun x hx ↦ by
  have ht0 : 0 ≤ t := (gelfandRadius_nonneg T).trans ht.le
  have ht' : gelfandRadius T < ‖t‖ := ht.trans_le (Real.le_norm_self t)
  refine C.hasSum_mem ((hasSum_resolvent_of_gelfandRadius_lt ht').mapL
    (ContinuousLinearMap.apply ℝ E x)) fun n ↦ ?_
  simpa [FunLike.coe_pow_eq_iterate] using
    C.smul_mem (hT.iterate n hx) (inv_nonneg.2 (pow_nonneg ht0 (n + 1)))

variable {C : ProperCone ℝ E} {f : StrongDual ℝ E} {x : E}

/-- **Resolvent blow-up gives approximate eigenvectors**: if `‖(tₙ - T)⁻¹ x‖ → ∞` with
`x ∈ C`, the normalized resolvents are unit vectors of `C` with `tₙ yₙ - T yₙ → 0`. -/
theorem exists_approx_eigenvector_of_tendsto_norm_resolvent (hT : MapsTo T C C) (hx : x ∈ C)
    {t : ℕ → ℝ} (htr : ∀ n, gelfandRadius T < t n)
    (hR : Tendsto (fun n ↦ ‖resolvent T (t n) x‖) atTop atTop) :
    ∃ y : ℕ → E, (∀ n, y n ∈ C) ∧ (∀ n, ‖y n‖ = 1) ∧
      Tendsto (fun n ↦ t n • y n - T (y n)) atTop (𝓝 0) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact not_tendsto_const_atTop (0 : ℝ) _ (by simpa using hR)
  have hR0 (n : ℕ) : resolvent T (t n) x ≠ 0 := fun h ↦ hx0 <| by
    simpa [h] using (T.smul_resolvent_apply_sub (htr n) x).symm
  refine ⟨fun n ↦ ‖resolvent T (t n) x‖⁻¹ • resolvent T (t n) x,
    fun n ↦ C.smul_mem (C.mapsTo_resolvent hT (htr n) hx) (by positivity),
    fun n ↦ by simp [norm_smul, hR0 n], ?_⟩
  have h₀ : Tendsto (fun n ↦ ‖resolvent T (t n) x‖⁻¹ • x) atTop (𝓝 0) := by
    simpa using hR.inv_tendsto_atTop.smul_const x
  refine h₀.congr fun n ↦ ?_
  rw [map_smul, smul_comm, ← smul_sub, T.smul_resolvent_apply_sub (htr n)]

end Complete

/-- **Collatz–Wielandt lower bound** for cones: a nonzero `y ∈ C` with `T y - c • y ∈ C`, `c ≥ 0`,
forces `c ≤ gelfandRadius T` when `C` is salient and `T C ⊆ C`: `Tⁿ y - cⁿ • y ∈ C`, and a
functional positive at `y` turns this into `cⁿ ≲ ‖Tⁿ‖`. -/
theorem le_gelfandRadius_of_sub_smul_mem {C : ProperCone ℝ E}
    (hC : (C : ConvexCone ℝ E).Salient) {T : E →L[ℝ] E} (hT : MapsTo T C C) {y : E}
    (hyC : y ∈ C) (hy0 : y ≠ 0) {c : ℝ} (hc : 0 ≤ c) (hcy : T y - c • y ∈ C) :
    c ≤ gelfandRadius T := by
  have hn (n : ℕ) : (T ^ n) y - c ^ n • y ∈ C := by
    induction n with
    | zero => simp
    | succ n ih =>
      have heq : (T ^ (n + 1)) y - c ^ (n + 1) • y =
          T ((T ^ n) y - c ^ n • y) + c ^ n • (T y - c • y) := by
        rw [pow_succ', mul_apply_eq_comp, pow_succ]
        simp only [map_sub, map_smul, smul_sub, mul_smul, smul_comm (c ^ n) c]
        abel
      rw [heq]
      exact C.add_mem (hT ih) (C.smul_mem hcy (pow_nonneg hc n))
  obtain ⟨f, hfC, hfy⟩ := exists_strongDual_pos_of_salient hC hyC hy0
  have hf : 0 < ‖f‖ * ‖y‖ := mul_pos (norm_pos_iff.2 fun h ↦ by simp [h] at hfy)
    (norm_pos_iff.2 hy0)
  refine le_gelfandRadius_of_mul_pow_le_norm_pow hc (div_pos hfy hf) fun n ↦ ?_
  have h₁ := hfC _ (hn n)
  rw [map_sub, map_smul, smul_eq_mul, sub_nonneg] at h₁
  rw [div_mul_eq_mul_div, div_le_iff₀ hf, mul_comm, ← mul_assoc]
  calc c ^ n * f y ≤ f ((T ^ n) y) := h₁
    _ ≤ ‖f‖ * ‖(T ^ n) y‖ := (Real.le_norm_self _).trans (f.le_opNorm _)
    _ ≤ ‖f‖ * (‖T ^ n‖ * ‖y‖) := by gcongr; exact (T ^ n).le_opNorm y
    _ = ‖T ^ n‖ * ‖f‖ * ‖y‖ := by ring

end ProperCone
