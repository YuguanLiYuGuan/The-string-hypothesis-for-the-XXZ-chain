import XXZ.PhaseThreeAtSignSecantSquare
import XXZ.PhaseThreeTangentMark

/-! Combining the two endpoint arguments in BETTER_PROOFS.
A vanishing upper difference reads the tip directly at height zero.
For occupied endpoints we use the exact square, and for unoccupied
endpoints the nonzero transfer limit. -/
noncomputable section
open Filter Polynomial Finset
open scoped Topology
namespace XXZ.Step61.Fixed.Anchor.RowDiff
open Comparison FusionPhysicalFrozenShift FusionPhysicalFrozenRows
variable {n : ℕ} {p p' : ℕ → Line n} {δ : ℕ → ℂ} {D : ℕ → ℂ[X]}
  {s : Sheet p}

theorem above_empty {j : ℕ} (hz : height s.f j = 0) (x : Line n) :
    atShift x s.f (j+1) (-1) = Fused.tip s.f x j := by
  have lt (i : Fin (2*n)) : s.f i < (j:ℤ) := by
    by_contra! he
    have := (height_iff (f := s.f) j).mpr ⟨i,he⟩
    omega
  have o : order s.f (j+1:ℕ) = 0 := by
    rw [order,← s.balanced]
    exact sum_congr rfl fun i _ => min_eq_right (by have := lt i; omega)
  simp only [atShift,o,zpow_zero,div_one,zpow_natCast,mul_neg_one,Fused.tip,hz,
    Nat.zero_div,pow_zero]

theorem Marked.empty_tip (h : Marked p p' s.f s.b δ D)
    {j : ℕ} (hz : height s.f j = 0) (hD : D (j+1) = 0) :
    Tendsto (Fused.tipDiff s.f p p' δ j) atTop (𝓝 0) := by
  have he := h.allDiff (j+1) (-1)
  simp only [hD,eval_zero,above_empty hz] at he
  exact he

private theorem lower_even {r : ℕ} (he : Even (r+1)) : 2 ≤ r+1 ∧ Even (r+1-2) := by
  obtain ⟨k,hk⟩ := he
  exact ⟨by omega,k-1,by omega⟩

theorem Marked.occupied_transfer (h : Marked p p' s.f s.b δ D) (r : ℕ)
    (hm : -1 ∈ ShapeData.O s.f s.b r) (high : ∀ e, r < e → D e = 0) :
    Tendsto (fun i => (Fused.scaledT s.f (p i) (r+1) -
      Fused.scaledT s.f (p' i) (r+1))/δ i) atTop (𝓝 0) := by
  have ev := ShapeData.regular s.data hm
  obtain ⟨hj,em⟩ := lower_even ev
  have ep := ev.add even_two
  obtain ⟨c,hc,hc',ne⟩ := h.ends _ ev
  have nc := ne r rfl hm
  obtain ⟨a,_,ha,_⟩ := h.ends _ em
  obtain ⟨b,_,hb,_⟩ := h.ends _ ep
  apply Fused.tip_to_transfer s.f p p' δ (r+1) hj h.same h.small nc nc hc hc'
    ⟨a,ha⟩ ⟨b,hb⟩ (h.tips _ em) (h.tips _ ev) (h.tips _ ep)
  intro hz
  have hp : 0 < height s.f r := ShapeData.occupied s.data
    (Multiset.card_pos.mpr fun e => by rw [e] at hm; simp at hm)
  have prev := Fused.Endpoint.previous_pos (f := s.f) hj
    (by simpa using (height_iff r).mp hp)
  have next : height s.f (r+1+2) = 0 := by
    rw [height_step s.f (r+1), height_step s.f (r+1+1)] at hz
    exact (Nat.add_eq_zero_iff.mp (Nat.add_eq_zero_iff.mp hz).2).2
  exact ⟨prev,h.empty_tip hz (high _ (by omega)),h.empty_tip next (high _ (by omega))⟩

theorem Marked.all_tips (h : Marked p p' s.f s.b δ D)
    (d : ∀ e, D e = 0)
    (tr : ∀ r : ℕ, 0 < height s.f r → Even (r+1) →
      Tendsto (fun i => (Fused.scaledT s.f (p i) (r+1) -
        Fused.scaledT s.f (p' i) (r+1))/δ i) atTop (𝓝 0))
    (free : ∀ r : ℕ, 0 < height s.f r → Even (r+1) → 0 < height s.f (r+1) →
      -1 ∉ ShapeData.O s.f s.b r → ∃ u : ℂ, u ≠ 0 ∧
        Tendsto (fun i => Fused.scaledT s.f (p' i) (r+1)) atTop (𝓝 u))
    (fuse : ∀ r : ℕ, 0 < height s.f r → Even (r+1) → -1 ∈ ShapeData.O s.f s.b r →
      ∀ᶠ z in cofinite, Tendsto (fun i =>
        (Fused.value (p i) (r+1) z - Fused.value (p' i) (r+1) z) /
          (p i).q^(height s.f (r+1)) / δ i) atTop (𝓝 0)) :
    ∀ j : ℕ, Even j → Tendsto (Fused.tipDiff s.f p p' δ j) atTop (𝓝 0) := by
  intro j he
  cases j with
  | zero =>
    apply (tendsto_const_nhds (x := (0:ℂ))).congr'
    filter_upwards [h.zero] with i hi
    rw [Fused.tipDiff,hi,sub_self,zero_div]
  | succ r =>
    rcases Nat.eq_zero_or_pos (height s.f (r+1)) with hz|pos
    · exact h.empty_tip hz (d _)
    have hp : 0 < height s.f r := by have := height_step s.f r; omega
    obtain ⟨c,hc,hc',ne⟩ := h.ends _ he
    by_cases hm : -1 ∈ ShapeData.O s.f s.b r
    · have ev := even_iff_two_dvd.mpr (ShapeData.even_height s.data (r+1) he)
      exact Fused.square_to_tip s.f p p' δ (r+1) he ev h.same h.small
        (ne r rfl hm) hc hc' (fuse r hp he hm)
    obtain ⟨u,nu,hu⟩ := free r hp he pos hm
    obtain ⟨hj,em⟩ := lower_even he
    exact Fused.transfer_to_tip s.f p p' δ (r+1) hj pos h.same h.small nu hu
      ⟨c,hc⟩ (h.tips _ em) (h.tips _ (he.add even_two)) (tr r hp he)

end XXZ.Step61.Fixed.Anchor.RowDiff
