import StringsIX.ThermoWindow

/-! Once exponential concentration is available, every assertion of
the required form for fixed-sector sequences passes to the full law.
The exponent is selected before the sector is sampled. -/
noncomputable section
namespace XXZ.StringsIX.Ensemble
open Filter Finset
open scoped Topology
variable {p : ℕ → ℕ → ℝ} {ν : ℝ}

open scoped Classical in
theorem from_sectors (hp : ∀ L m, 0 ≤ p L m)
    (hn : ∀ L, ∑ m ∈ range (L+1), p L m = 1)
    (ht : ∀ ε > 0, Tendsto (fun L => outside p ν L ε) atTop (𝓝 0))
    (f : ℕ → ℕ → ℕ → ℝ) (hf : ∀ k L m, f k L m ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ m : ℕ → ℕ, (∀ L, m L ≤ L) → Tendsto (fun L => (m L:ℝ)/L) atTop (𝓝 ν) →
        ∃ k, Tendsto (fun L => f k L (m L)) atTop (𝓝 0)) :
    ∃ k, Tendsto (fun L => ∑ m ∈ range (L+1), p L m * f k L m) atTop (𝓝 0) := by
  obtain ⟨a,ha,hw⟩ := shrink hp ht
  let S := fun L => {m : ℕ | m ≤ L ∧
    (outside p ν L (a L) < 1 → |(m:ℝ)/L-ν| < a L)}
  have hs (L : ℕ) : (S L).Nonempty := by
    by_cases hlt : outside p ν L (a L) < 1
    · by_contra hne
      have hbad (m : ℕ) (hm : m ∈ range (L+1)) : ¬ |(m:ℝ)/L-ν| < a L :=
        fun hd => hne ⟨m,by simpa using hm,fun _ => hd⟩
      have he : outside p ν L (a L) = ∑ m ∈ range (L+1), p L m :=
        sum_congr rfl fun m hm => if_neg (hbad m hm)
      exact hlt.ne (he.trans (hn L))
    · exact ⟨0,Nat.zero_le _,fun h₀ => (hlt h₀).elim⟩
  refine mixture hs hf (fun L => range (L+1)) p hp hn ?_ ?_
  · apply hw.congr'
    filter_upwards [hw.eventually (gt_mem_nhds zero_lt_one)] with L hL
    refine sum_congr rfl (fun m hm => ?_)
    have hm' : m ≤ L := by simpa using hm
    simp [S,hm',hL]
  intro m hm
  apply h m (fun L => (hm L).1)
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  filter_upwards [ha.eventually (gt_mem_nhds he),
    hw.eventually (gt_mem_nhds zero_lt_one)] with L hL he'
  rw [Real.dist_eq]
  exact ((hm L).2 he').trans hL

#print axioms from_sectors
end XXZ.StringsIX.Ensemble
end
