import StringsIX.LastCount
import Mathlib.Analysis.Complex.AbsMax

/-! Boundary data alone suffice to compare the orders. Use the maximum
principle on each compact set before restricting to germs at interior zeros. -/
noncomputable section
namespace XXZ.StringsIX.LastPair
open Set Filter MeromorphicOn XXZ.Step70.Angles.Rouche
open scoped Topology
variable {K : Set ℂ} {F G Q V : ℂ → ℂ}
theorem at_frontier (hK : IsCompact K) (hf : AnalyticOnNhd ℂ F K)
    (hg : AnalyticOnNhd ℂ G K) (hq : AnalyticOnNhd ℂ Q K) (hv : AnalyticOnNhd ℂ V K)
    (hb : ∀ z ∈ frontier K, F z ≠ 0) (hn : ∀ z ∈ K, Q z = 0 → V z ≠ 0)
    (hqf : ∀ z ∈ frontier K, Q z ≠ 0) (he : EqOn (V*F) (Q*G) (frontier K)) :
    count Q K ≤ count F K := by
  have dc {H : ℂ → ℂ} (ha : AnalyticOnNhd ℂ H K) : DiffContOnCl ℂ H K :=
    ⟨ha.differentiableOn,by rw [hK.isClosed.closure_eq]; exact ha.continuousOn⟩
  have he' := Complex.eqOn_closure_of_eqOn_frontier hK.isBounded
    (dc (hv.mul hf)) (dc (hq.mul hg)) he
  refine finsum_le_finsum ((divisor Q K).finiteSupport hK)
    ((divisor F K).finiteSupport hK) ?_
  intro z
  by_cases hz : z ∈ K
  · by_cases hzq : Q z = 0
    · have hin : z ∈ interior K := by
        by_contra k
        exact hqf z ⟨subset_closure hz,k⟩ hzq
      have e : V*F =ᶠ[𝓝 z] Q*G := by
        filter_upwards [mem_interior_iff_mem_nhds.mp hin] with w hw using he' (subset_closure hw)
      rw [hq.meromorphicOn.divisor_apply hz,hf.meromorphicOn.divisor_apply hz]
      apply WithTop.untop₀_le_untop₀ (order_finite hK hf hb z hz)
      rw [← meromorphicOrderAt_mul_of_ne_zero (f := F) (hv z hz) (hn z hz hzq),
        meromorphicOrderAt_congr (e.filter_mono nhdsWithin_le_nhds),
        meromorphicOrderAt_mul (hq z hz).meromorphicAt (hg z hz).meromorphicAt]
      exact le_add_of_nonneg_right (hg z hz).meromorphicOrderAt_nonneg
    · rw [divisor_zero hq hzq]
      exact hf.divisor_nonneg z
  · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz]
    exact hf.divisor_nonneg z

#print axioms at_frontier
end XXZ.StringsIX.LastPair
end
