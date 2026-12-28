import StringsIX.SwStrong
import StringsIX.ThermoMedian

/-! Choose the same physical median at each length, obtaining
convergence to the limiting field and the improved cost. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Filter Bethe Finset
open scoped Topology
set_option maxHeartbeats 1300000

theorem efficient_tilt {b z Δ ν : ℝ} {m : ℕ → ℕ} (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b Δ) (ν-1/2) z) :
    ∃ (Z : ℝ) (s : ℕ → Set.Icc (-Z) Z) (a ρ : ℝ),
      0 < a ∧ 0 ≤ ρ ∧ ρ < 1 ∧ Tendsto (fun n => (s n).val) atTop (𝓝 z) ∧
      ∀ᶠ n in atTop, a ≤ mass (m n) (freeExponent b (s n).val Δ n)*price ρ n := by
  obtain ⟨ε,hε,h⟩ := interior_of_limit hν hν' ht
  obtain ⟨Z,hZ,hu⟩ := median_tilt b Δ ε hε
  have hcont : Continuous (fun x : Set.Icc (-Z) Z => x.val) := continuous_subtype_val
  obtain ⟨C,hC⟩ := compact_size (continuous_const (y:=b)) hcont (continuous_const (y:=Δ))
  let A := cutPrice C ^ 4
  have ha : 0 < A := by unfold A cutPrice; positivity
  have hv (L : ℕ) : ∃ s : Set.Icc (-Z) Z,
      (ε*L ≤ (m L:ℝ) ∧ (m L:ℝ) ≤ (1-ε)*L) →
      let p := diagProb (freeExponent b s.val Δ L)
      (∑ x, below p (m L) x) = ∑ x, above p (m L) x := by
    by_cases hs : ε*L ≤ (m L:ℝ) ∧ (m L:ℝ) ≤ (1-ε)*L
    · obtain ⟨s,he⟩ := hu L (m L) hs.1 hs.2
      exact ⟨s,fun _ => he⟩
    exact ⟨⟨Z,neg_le_self hZ,le_rfl⟩,fun e => (hs e).elim⟩
  choose s hs using hv
  refine ⟨Z,s,1/(100*A),gain A,by positivity,(gain_range ha).1,(gain_range ha).2,?_,?_⟩
  · exact field_limit hν hν' ht hz s (show 0 < 1/(4*A) by positivity)
      (h.mono fun L hl => median_bound b (s L).val Δ (hC (s L)) _ (hs L hl))
  filter_upwards [h] with L hl
  have hk := free_self b (s L).val Δ L
  have hb := strong_mass (fun x => diag_nonneg hk x) (diag_sum hk) ha
     (splice_compare b (s L).val Δ (hC (s L))) (m L) (hs L hl)
  rw [div_le_iff₀ (by positivity),sector_diagonal]
  exact hb.trans_eq (by ring)

#print axioms efficient_tilt
end XXZ.AnnalsGibbs.Gibbs.Bond
end
