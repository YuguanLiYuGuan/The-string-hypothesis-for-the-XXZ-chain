import StringsIX.LastCount

/-! Fixed-length boundary limit in the last pair comparison. No
ordering of the zeros, implicit roots, or simple-root hypotheses. -/
noncomputable section
namespace XXZ.StringsIX.LastPair
open Set Filter MeromorphicOn XXZ.Step70.Angles.Rouche
open scoped Topology
variable {K : Set ℂ} {F Q : ℂ → ℂ} {ι : Type*} {l : Filter ι} [l.NeBot]
  {f g q v : ι → ℂ → ℂ}

theorem eventually_count (hK : IsCompact K) (hf : AnalyticOnNhd ℂ F K)
    (hb : ∀ z ∈ frontier K, F z ≠ 0)
    (h : TendstoUniformlyOn f F l (frontier K))
    (ha : ∀ᶠ i in l, AnalyticOnNhd ℂ (f i) K) :
    ∀ᶠ i in l, count (f i) K = count F K ∧ ∀ z ∈ frontier K, f i z ≠ 0 := by
  have hmin : ∃ ε > 0, ∀ z ∈ frontier K, ε ≤ ‖F z‖ := by
    rcases (frontier K).eq_empty_or_nonempty with he|hne
    · exact ⟨1,one_pos,by simp [he]⟩
    have hk : frontier K ⊆ K := frontier_subset_closure.trans hK.isClosed.closure_subset
    obtain ⟨z,hz,hz'⟩ := (hK.of_isClosed_subset isClosed_frontier hk).exists_isMinOn hne
      (hf.continuousOn.norm.mono hk)
    exact ⟨_,norm_pos_iff.mpr (hb z hz),fun _ h => hz' h⟩
  obtain ⟨ε,hε,he⟩ := hmin
  filter_upwards [ha,Metric.tendstoUniformlyOn_iff.mp h ε hε] with i hi hu
  have hlt (z) (hz : z ∈ frontier K) : ‖f i z - F z‖ < ‖F z‖ := by
    rw [← dist_eq_norm,dist_comm]
    exact (hu z hz).trans_le (he z hz)
  refine ⟨XXZ.Step70.Angles.Rouche.compare hK hf hi hlt,fun z hz heq => ?_⟩
  have ht := hlt z hz
  simp [heq] at ht

theorem resonant (hK : IsCompact K) (hf : AnalyticOnNhd ℂ F K) (hq : AnalyticOnNhd ℂ Q K)
    (hb : ∀ z ∈ frontier K, F z ≠ 0) (hc : ∀ z ∈ frontier K, Q z ≠ 0)
    (h : TendstoUniformlyOn f F l (frontier K)) (h' : TendstoUniformlyOn q Q l (frontier K))
    (ha : ∀ᶠ i in l, AnalyticOnNhd ℂ (f i) K ∧ AnalyticOnNhd ℂ (g i) K ∧
      AnalyticOnNhd ℂ (q i) K ∧ AnalyticOnNhd ℂ (v i) K)
    (hn : ∀ᶠ i in l, ∀ z ∈ K, q i z = 0 → v i z ≠ 0)
    (he : ∀ᶠ i in l, ∀ z ∈ K, v i*f i =ᶠ[𝓝 z] q i*g i) :
    count Q K ≤ count F K := by
  have h₁ := eventually_count hK hf hb h (ha.mono fun _ hu => hu.1)
  have h₂ := eventually_count hK hq hc h' (ha.mono fun _ hu => hu.2.2.1)
  obtain ⟨i,hF,hQ,⟨a,b,c,d⟩,n,e⟩ := (h₁.and (h₂.and (ha.and (hn.and he)))).exists
  rw [← hF.1,← hQ.1]
  exact divisible hK a b c d hF.2 n e

#print axioms eventually_count
#print axioms resonant
end XXZ.StringsIX.LastPair
end
