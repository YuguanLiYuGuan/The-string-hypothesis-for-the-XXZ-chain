/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Source: https://github.com/or4nge19/MCMC/blob/581afc0b974c78d53eb2ac671cf6d28be2c35c69/MCMC/ToMathlib/Analysis/Normed/Operator/Compact/RieszSchauder.lean
Modified for Lean 4.36.0. See README.md for the changes and retained results.
-/
module

public import Mathlib.Analysis.Normed.Module.Complemented
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
public import KR.AscentDescent
public import KR.KerRangePow

@[expose] public section

open Filter Topology

section Invariance

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  (S : X →L[𝕜] X) (μ : 𝕜) (n : ℕ)

/-- `ker ((S - μ • 1) ^ n)` is `S`-invariant. -/
theorem ContinuousLinearMap.ker_sub_smul_one_pow_mem_invtSubmodule :
    ((S - μ • 1) ^ n).ker ∈ Module.End.invtSubmodule (S : Module.End 𝕜 X) :=
  ((((Commute.refl S).sub_right ((Commute.one_right S).smul_right μ)).pow_right n).map
    ContinuousLinearMap.toLinearMapRingHom).ker_mem_invtSubmodule

/-- `range ((S - μ • 1) ^ n)` is `S`-invariant. -/
theorem ContinuousLinearMap.range_sub_smul_one_pow_mem_invtSubmodule :
    ((S - μ • 1) ^ n).range ∈ Module.End.invtSubmodule (S : Module.End 𝕜 X) :=
  ((((Commute.refl S).sub_right ((Commute.one_right S).smul_right μ)).pow_right n).map
    ContinuousLinearMap.toLinearMapRingHom).range_mem_invtSubmodule

end Invariance

section Projection

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X] {N M : Submodule 𝕜 X}

/-- If `N` and `M` are topological complements and `A` maps `M` bijectively onto itself, then
`A * (1 - P) + P` is invertible, where `P` is the projection onto `N` along `M`. -/
theorem Submodule.IsTopCompl.isUnit_mul_one_sub_projectionL_add (h : N.IsTopCompl M)
    {A : X →L[𝕜] X} (hA : Set.BijOn A M M) :
    IsUnit (A * (1 - N.projectionL M h) + N.projectionL M h) := by
  set P := N.projectionL M h
  have hPP (x : X) : P (P x) = P x :=
    Submodule.projectionL_apply_left h ⟨P x, Submodule.projectionL_apply_mem h x⟩
  have hQ (x : X) : x - P x ∈ M :=
    (Submodule.projectionL_apply_eq_zero_iff h).mp (by rw [map_sub, hPP, sub_self])
  have hB (x : X) : (A * (1 - P) + P) x = A (x - P x) + P x := rfl
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
  · rw [hB] at hx
    have hPxM : P x ∈ M := by
      rw [eq_neg_of_add_eq_zero_right hx]
      exact M.neg_mem (hA.mapsTo (hQ x))
    have hPx : P x = 0 :=
      Submodule.disjoint_def.mp h.isCompl.disjoint _ (Submodule.projectionL_apply_mem h x) hPxM
    have hAx : A (x - P x) = A 0 := by rw [map_zero, ← hx, hPx, add_zero]
    have hx0 : x - P x = 0 := hA.injOn (hQ x) M.zero_mem hAx
    rwa [hPx, sub_zero] at hx0
  · obtain ⟨m, hm, hAm⟩ := hA.surjOn (hQ y)
    have hPm : P m = 0 := (Submodule.projectionL_apply_eq_zero_iff h).mpr hm
    refine ⟨P y + m, ?_⟩
    rw [hB, map_add, hPP, hPm, add_zero, add_sub_cancel_left, hAm, sub_add_cancel]

end Projection

namespace IsCompactOperator

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {S : X →L[𝕜] X} {μ : 𝕜}

/-- **Finite ascent**, eventual form: `ker ((S - μ • 1) ^ n) = ker ((S - μ • 1) ^ (n + 1))` for
all large `n`. -/
theorem eventually_ker_pow_eq_ker_pow_succ (hS : IsCompactOperator S) (hμ : μ ≠ 0) :
    ∀ᶠ n in atTop, ((S - μ • 1) ^ n).ker = ((S - μ • 1) ^ (n + 1)).ker := by
  obtain ⟨p, hp⟩ := hS.exists_ker_pow_eq_ker_pow_succ hμ
  filter_upwards [eventually_ge_atTop p] with n hn
  simpa only [ContinuousLinearMap.toLinearMap_pow] using
    Module.End.ker_pow_eq_ker_pow_succ_of_le (f := ((S - μ • 1 : X →L[𝕜] X) : Module.End 𝕜 X))
      (by simpa only [ContinuousLinearMap.toLinearMap_pow] using hp) hn

/-- **Finite descent**, eventual form: `range ((S - μ • 1) ^ n) = range ((S - μ • 1) ^ (n + 1))`
for all large `n`. -/
theorem eventually_range_pow_eq_range_pow_succ (hS : IsCompactOperator S) (hμ : μ ≠ 0) :
    ∀ᶠ n in atTop, ((S - μ • 1) ^ n).range = ((S - μ • 1) ^ (n + 1)).range := by
  obtain ⟨q, hq⟩ := hS.exists_range_pow_eq_range_pow_succ hμ
  filter_upwards [eventually_ge_atTop q] with n hn
  simpa only [ContinuousLinearMap.toLinearMap_pow] using
    Module.End.range_pow_eq_range_pow_succ_of_le
      (f := ((S - μ • 1 : X →L[𝕜] X) : Module.End 𝕜 X))
      (by simpa only [ContinuousLinearMap.toLinearMap_pow] using hq) hn

/-- **Riesz decomposition**: for all large `n`, `ker ((S - μ • 1) ^ n)` and
`range ((S - μ • 1) ^ n)` are complements. -/
theorem eventually_isCompl_ker_pow_range_pow (hS : IsCompactOperator S) (hμ : μ ≠ 0) :
    ∀ᶠ n in atTop, IsCompl ((S - μ • 1) ^ n).ker ((S - μ • 1) ^ n).range := by
  filter_upwards [hS.eventually_ker_pow_eq_ker_pow_succ hμ,
    hS.eventually_range_pow_eq_range_pow_succ hμ] with n hk hr
  simpa only [ContinuousLinearMap.toLinearMap_pow] using
    Module.End.isCompl_ker_pow_range_pow (f := ((S - μ • 1 : X →L[𝕜] X) : Module.End 𝕜 X))
      (by simpa only [ContinuousLinearMap.toLinearMap_pow] using hk)
      (by simpa only [ContinuousLinearMap.toLinearMap_pow] using hr)

/-- For all large `n`, `S - μ • 1` maps `range ((S - μ • 1) ^ n)` bijectively onto itself. -/
theorem eventually_bijOn_range_pow (hS : IsCompactOperator S) (hμ : μ ≠ 0) :
    ∀ᶠ n in atTop, Set.BijOn ⇑(S - μ • 1 : X →L[𝕜] X) (((S - μ • 1) ^ n).range : Set X)
      (((S - μ • 1) ^ n).range : Set X) := by
  filter_upwards [eventually_ge_atTop 1, hS.eventually_isCompl_ker_pow_range_pow hμ,
    hS.eventually_range_pow_eq_range_pow_succ hμ] with n hn hc hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨?_, fun x hx y hy hxy ↦ ?_, ?_⟩
  · rintro - ⟨y, rfl⟩
    exact ⟨(S - μ • 1) y,
      DFunLike.congr_fun (Commute.self_pow (S - μ • 1 : X →L[𝕜] X) (k + 1)).eq.symm y⟩
  · have hxy' : (S - μ • 1) (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hk : x - y ∈ ((S - μ • 1) ^ (k + 1)).ker := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, pow_succ, mul_apply_eq_comp, hxy',
        map_zero]
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp hc.disjoint _ hk (sub_mem hx hy))
  · rintro - ⟨y, rfl⟩
    obtain ⟨z, hz⟩ : ((S - μ • 1) ^ (k + 1)) y ∈ ((S - μ • 1) ^ (k + 1 + 1)).range :=
      hr ▸ LinearMap.mem_range_self _ y
    exact ⟨((S - μ • 1) ^ (k + 1)) z, LinearMap.mem_range_self _ z,
      (DFunLike.congr_fun (pow_succ' (S - μ • 1) (k + 1)) z).symm.trans hz⟩

variable [CompleteSpace X]

/-- **Riesz projection**: for some `n > 0` there is a continuous idempotent `P` with range
`ker ((S - μ • 1) ^ n)` and kernel `range ((S - μ • 1) ^ n)`; it commutes with `S`, and
`(S - μ • 1) * (1 - P) + P` is invertible. -/
theorem exists_isIdempotentElem_range_eq_ker_pow (hS : IsCompactOperator S) (hμ : μ ≠ 0) :
    ∃ n, 0 < n ∧ ∃ P : X →L[𝕜] X, IsIdempotentElem P ∧ P.range = ((S - μ • 1) ^ n).ker ∧
      P.ker = ((S - μ • 1) ^ n).range ∧ Commute S P ∧ IsUnit ((S - μ • 1) * (1 - P) + P) := by
  obtain ⟨n, hn, hc, hb⟩ := ((eventually_gt_atTop 0).and
    ((hS.eventually_isCompl_ker_pow_range_pow hμ).and (hS.eventually_bijOn_range_pow hμ))).exists
  have htc := Submodule.IsCompl.isTopCompl_of_isClosed hc ((S - μ • 1) ^ n).isClosed_ker
    (hS.isClosed_range_pow hμ n)
  have hP := Submodule.isIdempotentElem_projectionL htc
  refine ⟨n, hn, _, hP, Submodule.range_projectionL htc, Submodule.ker_projectionL htc,
    ((ContinuousLinearMap.IsIdempotentElem.commute_iff hP).mpr ⟨?_, ?_⟩).symm,
    htc.isUnit_mul_one_sub_projectionL_add hb⟩
  · rw [Submodule.range_projectionL]
    exact S.ker_sub_smul_one_pow_mem_invtSubmodule μ n
  · rw [Submodule.ker_projectionL]
    exact S.range_sub_smul_one_pow_mem_invtSubmodule μ n

end IsCompactOperator
