import XXZ.EndpointSlope
import XXZ.Step37Walls

/-! Step 61, step61_lead.md eq. (4). At most one adjacent transposition
can take a word to a different fixed word. Hence the sum of squares of
the entries of its hopping row is exactly its wall count. -/

noncomputable section
open Finset Matrix
namespace XXZ.Step61.Fixed
open Step33 Step34 Step36 Step37

variable {n : ℕ}

private lemma no_later_hop {s t : Word n} {j k : Fin (2*n-1)}
    (hj : hop s j = some t) (hk : hop s k = some t) (hjk : j < k) : False := by
  obtain ⟨hu, hj'⟩ := wal_hop_eq_some_iff.mp hj
  have hk' := (wal_hop_eq_some_iff.mp hk).2
  have a : left j ≠ left k := fun e => hjk.ne (Fin.ext (congrArg (fun x : Fin (2*n) => x.val) e))
  have b : left j ≠ right k := by
    intro e
    have hv : j.val = k.val+1 := congrArg Fin.val e
    omega
  have h1 : left j ∈ t.val ↔ right j ∈ s.val := by
    rw [hj', Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_left]
  have h2 : left j ∈ t.val ↔ left j ∈ s.val := by
    rw [hk', Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne a b]
  exact hu (h2.symm.trans h1)

theorem hopping_sq_eq_neg (s t : Word n) : (hopping n s t)^2 = -hopping n s t := by
  let I := univ.filter fun j : Fin (2*n-1) => hop s j = some t
  have hc : I.card ≤ 1 := by
    refine card_le_one.mpr fun j hj k hk => ?_
    have hj' := (mem_filter.mp hj).2
    have hk' := (mem_filter.mp hk).2
    rcases lt_trichotomy j k with h | h | h
    · exact (no_later_hop hj' hk' h).elim
    · exact h
    · exact (no_later_hop hk' hj' h).elim
  rw [hopping_eq_hopQ, wal_hopQ_apply]
  change ((-(I.card : ℚ) : ℚ) : ℝ)^2 = -((-(I.card : ℚ) : ℚ) : ℝ)
  rcases (show I.card = 0 ∨ I.card = 1 by omega) with h | h <;> norm_num [h]

theorem hopping_row_sq (s : Word n) :
    ∑ t, (hopping n s t)^2 = (domainWallCount s : ℝ) := by
  have h := hopping_mulVec (fun _ => 1) s
  simp only [Matrix.mulVec, dotProduct, mul_one] at h
  simp only [hopping_sq_eq_neg, Finset.sum_neg_distrib, h, neg_neg]
  have hw : domainWallCount s =
      ∑ j : Fin (2*n-1), if (left j ∈ s.val ↔ right j ∈ s.val) then 0 else 1 := rfl
  rw [hw]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  split
  · next he => rw [hop_none he]; rfl
  · next he => obtain ⟨t, ht, _⟩ := hop_some he; rw [ht]; rfl

/-- Hopping and diagonal part of the centered Hamiltonian have disjoint supports. -/
theorem hamiltonian_row_sq (s : Word n) (Δ : ℝ) :
    ∑ t, ((hopping n + Δ • W n - (Δ * n) • (1 : Mat n)) s t)^2 =
     domainWallCount s + Δ^2 * ((domainWallCount s : ℝ) - n)^2 := by
  have hz : hopping n s s = 0 := by rw [hopping_eq_hopQ, wal_hopQ_diag]; norm_num
  have he : (∑ t : Word n, if s = t then Δ^2 * ((domainWallCount s : ℝ) - n)^2 else 0) =
      Δ^2 * ((domainWallCount s : ℝ) - n)^2 := by simp
  conv_rhs => lhs; rw [← hopping_row_sq s]
  rw [← he, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : s = t
  · subst t
    simp [hz, W]
    ring
  · simp [W, h]

end XXZ.Step61.Fixed
