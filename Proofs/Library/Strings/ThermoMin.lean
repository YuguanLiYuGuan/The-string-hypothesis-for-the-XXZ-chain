import StringsIX.SlopeIXRange

/-! The reference field is the only accumulation point of bounded
sequences almost minimizing the thermodynamic variational expression. -/
noncomputable section
namespace XXZ.StringsIX.SlopeIX
open Set Filter Metric
open scoped Topology

theorem approximate_tilt {p : ℝ → ℝ} {S : Set ℝ} {z a : ℝ}
    (h : ConvexOn ℝ univ p) (hs : StrictMidpoint p) (hz : IsSubgradient p z a)
    (hc : IsCompact S) {x q : ℕ → ℝ} (hx : ∀ n, x n ∈ S)
    (ht : Tendsto q atTop (𝓝 (p z-z*a)))
    (he : ∀ᶠ n in atTop, p (x n) - x n*a ≤ q n) : Tendsto x atTop (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let F := S ∩ (ball z ε)ᶜ
  by_cases hh : F.Nonempty
  · have cf : IsCompact F := hc.inter_right isOpen_ball.isClosed_compl
    have hf : Continuous (fun y => p y-y*a) := (continuous h).sub
      (continuous_id.mul continuous_const)
    obtain ⟨y,hy,hy'⟩ := cf.exists_isMinOn hh hf.continuousOn
    have hne : z ≠ y := by
      intro hzy
      exact hy.2 (by rw [←hzy];exact mem_ball_self hε)
    filter_upwards [he,ht.eventually (gt_mem_nhds (strict_minimum hs hz hne))] with n hn hq
    by_contra hbad
    exact hq.not_ge ((hy' (show x n ∈ F from ⟨hx n,hbad⟩)).trans hn)
  · exact .of_forall (fun n => by
      by_contra hbad
      exact hh ⟨x n,hx n,hbad⟩)

#print axioms approximate_tilt
end XXZ.StringsIX.SlopeIX
end
