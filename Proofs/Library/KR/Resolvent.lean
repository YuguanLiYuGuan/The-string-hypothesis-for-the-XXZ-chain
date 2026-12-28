/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Source: https://github.com/or4nge19/MCMC/blob/581afc0b974c78d53eb2ac671cf6d28be2c35c69/MCMC/ToMathlib/Analysis/Normed/Algebra/Resolvent.lean
Modified for Lean 4.36.0. See README.md for the changes and retained results.
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius

@[expose] public section

open Filter Topology

variable {𝕜 A : Type*} [NormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]

/-- Lower bound for the Gelfand radius: `K * cⁿ ≤ ‖aⁿ‖` for all `n`, with `K > 0`, gives
`c ≤ gelfandRadius a`. -/
theorem le_gelfandRadius_of_mul_pow_le_norm_pow {a : A} {c K : ℝ} (hc : 0 ≤ c) (hK : 0 < K)
    (h : ∀ n, K * c ^ n ≤ ‖a ^ n‖) : c ≤ gelfandRadius a := by
  have hlim : Tendsto (fun n : ℕ ↦ K ^ (n : ℝ)⁻¹ * c) atTop (𝓝 c) := by
    simpa using (((Real.continuous_const_rpow hK.ne').tendsto' 0 1 (Real.rpow_zero _)).comp
      tendsto_inv_atTop_nhds_zero_nat).mul_const c
  refine le_of_tendsto_of_tendsto hlim (tendsto_gelfandRadius a) ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  calc K ^ (n : ℝ)⁻¹ * c = (K * c ^ n) ^ (n : ℝ)⁻¹ := by
        rw [Real.mul_rpow hK.le (by positivity), Real.pow_rpow_inv_natCast hc hn]
    _ ≤ ‖a ^ n‖ ^ (n : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) (h n) (by positivity)

variable [CompleteSpace A]

/-- Below Gelfand radius `1` the geometric series converges. -/
theorem summable_pow_of_gelfandRadius_lt_one {a : A} (h : gelfandRadius a < 1) :
    Summable (a ^ ·) := by
  obtain ⟨s, hs, hs1⟩ := exists_between h
  obtain ⟨C, -, hb⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt a hs
  exact .of_norm_bounded ((summable_geometric_of_lt_one
    ((gelfandRadius_nonneg a).trans hs.le) hs1).mul_left C) hb

/-- **Neumann series beyond the Gelfand radius**: `k - a` is a unit whose inverse is
`∑ₙ k⁻ⁿ⁻¹ • aⁿ`. -/
theorem exists_unit_hasSum_of_gelfandRadius_lt {a : A} {k : 𝕜} (hk : gelfandRadius a < ‖k‖) :
    ∃ u : Aˣ, (u : A) = algebraMap 𝕜 A k - a ∧
      HasSum (fun n : ℕ ↦ (k ^ (n + 1))⁻¹ • a ^ n) ↑u⁻¹ := by
  have hk0 : k ≠ 0 := norm_pos_iff.1 ((gelfandRadius_nonneg a).trans_lt hk)
  have hu : gelfandRadius (k⁻¹ • a) < 1 := by
    rwa [gelfandRadius_smul, norm_inv, inv_mul_lt_one₀ (norm_pos_iff.2 hk0)]
  have hs := summable_pow_of_gelfandRadius_lt_one hu
  have hsub : algebraMap 𝕜 A k - a = k • (1 - k⁻¹ • a) := by
    simp [smul_sub, smul_smul, hk0, Algebra.algebraMap_eq_smul_one]
  refine ⟨⟨_, k⁻¹ • ∑' n, (k⁻¹ • a) ^ n, ?_, ?_⟩, rfl, ?_⟩
  · simp [hsub, hk0, hs.one_sub_mul_tsum_pow]
  · simp [hsub, hk0, hs.tsum_pow_mul_one_sub]
  · convert hs.hasSum.const_smul k⁻¹ using 2 with n
    simp [smul_pow, smul_smul, pow_succ, mul_comm]

theorem mem_resolventSet_of_gelfandRadius_lt {a : A} {k : 𝕜} (hk : gelfandRadius a < ‖k‖) :
    k ∈ resolventSet 𝕜 a := by
  obtain ⟨u, hu, -⟩ := exists_unit_hasSum_of_gelfandRadius_lt hk
  exact ⟨u, hu⟩

theorem hasSum_resolvent_of_gelfandRadius_lt {a : A} {k : 𝕜} (hk : gelfandRadius a < ‖k‖) :
    HasSum (fun n : ℕ ↦ (k ^ (n + 1))⁻¹ • a ^ n) (resolvent a k) := by
  obtain ⟨u, hu, hsum⟩ := exists_unit_hasSum_of_gelfandRadius_lt hk
  rwa [resolvent, ← hu, Ring.inverse_unit]

/-- Beyond the Gelfand radius, the resolvent is a right inverse of `k - a`. -/
theorem algebraMap_sub_mul_resolvent_of_gelfandRadius_lt {a : A} {k : 𝕜}
    (hk : gelfandRadius a < ‖k‖) : (algebraMap 𝕜 A k - a) * resolvent a k = 1 := by
  obtain ⟨u, hu, -⟩ := exists_unit_hasSum_of_gelfandRadius_lt hk
  rw [resolvent, ← hu, Ring.inverse_unit, Units.mul_inv]

/-- Beyond the Gelfand radius, the resolvent is a left inverse of `k - a`. -/
theorem resolvent_mul_algebraMap_sub_of_gelfandRadius_lt {a : A} {k : 𝕜}
    (hk : gelfandRadius a < ‖k‖) : resolvent a k * (algebraMap 𝕜 A k - a) = 1 := by
  obtain ⟨u, hu, -⟩ := exists_unit_hasSum_of_gelfandRadius_lt hk
  rw [resolvent, ← hu, Ring.inverse_unit, Units.inv_mul]

/-- Every spectral value has norm at most the Gelfand radius, over any normed field. Over `ℂ`
this is an equality (`spectrum.spectralRadius_eq_gelfandRadius`). -/
theorem spectralRadius_le_gelfandRadius (a : A) :
    spectralRadius 𝕜 a ≤ ENNReal.ofReal (gelfandRadius a) := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun k hk ↦ ?_
  rw [← eNorm_eq_nnNorm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal <| not_lt.1 fun h ↦ hk (mem_resolventSet_of_gelfandRadius_lt h)
