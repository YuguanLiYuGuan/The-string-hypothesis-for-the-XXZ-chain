import XXZ.PhaseFourGAngleRouche

/-! Divisibility at the last pair in §6.1. The inequality survives
a resonant limit without noncollision of the limiting Q's. Here F,G
are the two scalar sums and Q and V consecutive translates. -/
noncomputable section
namespace XXZ.StringsIX.LastPair
open Set Filter MeromorphicOn XXZ.Step70.Angles.Rouche
open scoped Topology
variable {K : Set ℂ} {F G Q V : ℂ → ℂ}

theorem divisible (hK : IsCompact K) (hf : AnalyticOnNhd ℂ F K)
    (hg : AnalyticOnNhd ℂ G K) (hq : AnalyticOnNhd ℂ Q K) (hv : AnalyticOnNhd ℂ V K)
    (hb : ∀ z ∈ frontier K, F z ≠ 0) (hn : ∀ z ∈ K, Q z = 0 → V z ≠ 0)
    (he : ∀ z ∈ K, V*F =ᶠ[𝓝 z] Q*G) :
    count Q K ≤ count F K := by
  refine finsum_le_finsum ((divisor Q K).finiteSupport hK)
    ((divisor F K).finiteSupport hK) ?_
  intro z
  by_cases hz : z ∈ K
  · by_cases hzq : Q z = 0
    · rw [hq.meromorphicOn.divisor_apply hz,hf.meromorphicOn.divisor_apply hz]
      apply WithTop.untop₀_le_untop₀ (order_finite hK hf hb z hz)
      rw [← meromorphicOrderAt_mul_of_ne_zero (f := F) (hv z hz) (hn z hz hzq),
        meromorphicOrderAt_congr ((he z hz).filter_mono nhdsWithin_le_nhds),
        meromorphicOrderAt_mul (hq z hz).meromorphicAt (hg z hz).meromorphicAt]
      exact le_add_of_nonneg_right (hg z hz).meromorphicOrderAt_nonneg
    · rw [divisor_zero hq hzq]
      exact hf.divisor_nonneg z
  · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz]
    exact hf.divisor_nonneg z

#print axioms divisible
end XXZ.StringsIX.LastPair
end
