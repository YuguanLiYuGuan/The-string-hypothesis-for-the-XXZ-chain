import StringsIX.OpSegSubdivision
import StringsIX.OpSegEnds

/-! The local estimates sufficient for a finite subdivision. The
factor 42 matches the simultaneous estimate for the three corrections.
At a period we retain both endpoint errors separately. -/
noncomputable section
namespace XXZ.StringsIX.Segment
open Finset
set_option maxHeartbeats 1100000
variable {q h : ℕ → ℂ} {i k j : ℕ} {δ : ℝ} {H : ℕ → ℝ}

theorem Split.of_corrections (hik : i < k) (hkj : k < j) (hd : δ ≤ 1/64)
    (hl : ‖p q h i k - 1‖ ≤ δ) (hr : ‖p q h k j - 1‖ ≤ δ)
    (hp : ‖p q h i j - 1‖ ≤ δ)
    (hx : ‖xi q h i k j‖ ≤ 42*δ) : Split q h δ i k j := by
  have he : 8*δ < ‖1 - xi q h i k j‖ := by
    have hn := norm_sub_norm_le (1:ℂ) (xi q h i k j)
    rw [norm_one] at hn
    linarith
  exact ⟨hik,hkj,hl,hr,hp,(actual_small hik hkj hl hr hp (by linarith) he).1⟩

/-- In a segment with no equal interior heights it suffices to
verify the estimates only at the maximizing edge of each strict
subsegment. -/
theorem Subdivision.of_comparisons (hs : Strict H i j) (hd : δ ≤ 1/64)
    (ht : Set.InjOn H (Set.Ioo i j))
    (he : ∀ a b k, i ≤ a → b ≤ j → Strict H a b → a < k → k < b →
      (∀ n, a < n → n < b → H n ≤ H k) →
      ‖p q h a k - 1‖ ≤ δ ∧ ‖p q h k b - 1‖ ≤ δ ∧ ‖p q h a b - 1‖ ≤ δ ∧
      ‖xi q h a k b‖ ≤ 42*δ) :
    Subdivision q h δ H i j := by
  refine .of_strict hs ?_
  intro a b ha hb hstrict hlen
  have hn : (Ioo a b).Nonempty := ⟨a+1,mem_Ioo.mpr ⟨Nat.lt_succ_self a,hlen⟩⟩
  obtain ⟨k,hk,hmax⟩ := exists_max_image (Ioo a b) H hn
  obtain ⟨hak,hkb⟩ := mem_Ioo.mp hk
  have hle (n : ℕ) (han : a < n) (hnb : n < b) := hmax n (mem_Ioo.mpr ⟨han,hnb⟩)
  obtain ⟨hl,hr,hp,hx⟩ := he a b k ha hb hstrict hak hkb hle
  refine ⟨k,.of_corrections hak hkb hd hl hr hp hx,?_⟩
  intro n han hnb hne
  exact (hle n han hnb).lt_of_ne fun heq =>
    hne (ht ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ heq)

theorem period_near {ω : ℂ} (hij : i < j) (ho : ω^2 = 1)
    (hi : h i ≠ 0) (hj : h j ≠ 0) (hq : q i ≠ 0) (hq' : q (i+1) ≠ 0)
    (ha : q j = ω * q i) (hb : q (j+1) = ω * q (i+1))
    (hc : ‖C q h i j / h i‖ + ‖C q h i j / h j‖ ≤ 28*δ) :
    Near q h δ i j := by
  obtain ⟨hz,hw⟩ := period hij ho hi hj hq hq' ha hb
  have hω : ‖ω‖ = 1 := by rcases sq_eq_one_iff.mp ho with h | h <;> simp [h]
  rwa [Near,hz,hw,add_sub_cancel_left,add_sub_cancel_left,norm_mul,norm_mul,hω,
    one_mul,one_mul]

#print axioms XXZ.StringsIX.Segment.Split.of_corrections
#print axioms XXZ.StringsIX.Segment.Subdivision.of_comparisons
#print axioms XXZ.StringsIX.Segment.period_near
end XXZ.StringsIX.Segment
end
