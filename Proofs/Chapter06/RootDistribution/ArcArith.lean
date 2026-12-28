import AnnalsGibbs.ClaudeTBATieP

/-!
The edges of an arc for Δ = cos πα, 0 < α ≤ 1/2 (13b_precision.tex:121-128, 168-176, 184-187).

Offsets of heights from π are measured in units of π; `nd p` is the distance of p from 2ℤ.  Row r of the table has the lengths
u, v, the remainders A ≥ c and the orientation σ; t' has the offset σA and g' = t' + 2va.  The edges of the segment of row r are
`offG α r + 2kα`, 0 ≤ k ≤ u + 2v, from -g' to g'.

* `strongest`: the interior edges with the smallest distance πA_r are ±t', after v and u+v steps; no interior edge is closer
  (`Ang.Tie.nd_arc`).
* `no_ties`: for small y ≠ 0 no two interior edges have the same distance.
* `between_not_end`: an edge strictly between t' and g' is no end edge of a recorded arc.
* `between_row`: its distance lies strictly between A_q and A_q + c_q for some row q ≥ 1.
* `run_back`: the arc between the two strongest interior edges of row r is the full arc of an earlier row, or has length one.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Original
open Lim Seg Plane Ang Ang.Tie

variable {α : ℝ} {Λ : ℕ∞}

/-! ### Distances and multiples -/

/-- Equal distances from 2ℤ: the offsets agree up to the sign modulo 2. -/
theorem nd_eq_cases {p p' : ℝ} (h : nd p = nd p') : ∃ m : ℤ, p = p' + 2 * m ∨ p = -p' + 2 * m := by
  obtain ⟨w, n, hw, rfl⟩ := nd_rep p
  obtain ⟨w', n', hw', rfl⟩ := nd_rep p'
  rw [nd_of hw, nd_of hw'] at h
  rcases abs_eq_abs.1 h with rfl | rfl
  · exact ⟨n - n', Or.inl (by push_cast; ring)⟩
  · exact ⟨n + n', Or.inr (by push_cast; ring)⟩

/-- The offset with a given distance. -/
theorem nd_cases {p A : ℝ} (h : nd p = A) : ∃ m : ℤ, p = A + 2 * m ∨ p = -A + 2 * m := by
  obtain ⟨w, n, hw, rfl⟩ := nd_rep p
  rw [nd_of hw] at h
  rcases abs_choice w with h1 | h1 <;> rw [h1] at h
  · exact ⟨n, Or.inl (by rw [h])⟩
  · exact ⟨n, Or.inr (by rw [← h]; ring)⟩

/-- The arc of row r+1 has the length u_r + 2v_r. -/
theorem len_succ (h : α ≤ 1/2) (r : ℕ) : (row α (r+1)).u + (row α (r+1)).v = (row α r).u + 2 * (row α r).v := by
  rw [row_succ h r]
  by_cases hs : (row α r).d < (row α r).c
  · rw [Step.next_sw _ hs]; dsimp only; omega
  · rw [Step.next_not _ hs]; dsimp only; omega

/-- Every row up to Λ satisfies the invariants. -/
theorem inv_of_le (hL : IsLen α Λ) {q : ℕ} (h : (q:ℕ∞) ≤ Λ) : (row α q).Inv := by
  rcases Nat.eq_zero_or_pos q with rfl | h1
  · exact row_zero_inv hL.pos hL.le_half
  · exact (hL.adm h1 h).inv q le_rfl

/-- For 0 < |m| < u + v the multiple mα is no integer. -/
theorem multiple_ne {j : ℕ} (hI : (row α j).Inv) {m : ℤ} (h0 : m ≠ 0) (h1 : |m| < (row α j).u + (row α j).v) (n : ℤ) :
    (m:ℝ) * α ≠ n := by
  intro h
  have h2 : ∃ n : ℤ, (0:ℝ) + (row α j).σ * m * α = n := by
    rcases Ang.sg_cases α j with e | e <;> rw [e]
    · exact ⟨n, by linarith⟩
    · exact ⟨-n, by push_cast; linarith⟩
  obtain ⟨a, e, h3, h4⟩ := (lattice hI m 0).1 h2
  have hc := hI.c_pos
  have hA := hc.trans_le hI.c_le
  have hu : (0:ℤ) ≤ (row α j).u := by positivity
  have hv : (0:ℤ) ≤ (row α j).v := by positivity
  obtain ⟨h5, h6⟩ := abs_lt.1 h1
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have ha' : (a:ℝ) < 0 := by exact_mod_cast ha
    have he : (e:ℝ) < 0 := by by_contra hcon; nlinarith [mul_nonneg (not_lt.1 hcon) hc.le]
    have he' : e < 0 := by exact_mod_cast he
    nlinarith
  · have he : (e:ℝ) = 0 := by
      have : (e:ℝ) * (row α j).c = 0 := by push_cast at h4; linarith
      exact (mul_eq_zero.1 this).resolve_right hc.ne'
    have he' : e = 0 := by exact_mod_cast he
    subst he'; exact h0 (by rw [h3]; ring)
  · have ha' : (0:ℝ) < a := by exact_mod_cast ha
    have he : (0:ℝ) < e := by by_contra hcon; nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hcon)) hc.le]
    have he' : 0 < e := by exact_mod_cast he
    nlinarith

/-! ### The strongest interior edges -/

/-- 13b_precision.tex:121-127: the strongest interior edges of the segment of row r come after v and u+v steps, and
there are no others. -/
theorem strongest (hL : IsLen α Λ) {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ) {k : ℕ} (hk : 0 < k)
    (hk' : k < (row α r).u + 2 * (row α r).v) :
    nd (offG α r + 2 * k * α) = (row α r).A ↔ k = (row α r).v ∨ k = (row α r).u + (row α r).v := by
  obtain ⟨n₀, n₁, n₂, n₃, -, s1, s2, -⟩ := steps_tie hL h
  have hI := inv_of_le hL h
  have hD := len_succ hL.le_half r
  have hA := abs_offA hL h
  have hA1 := (inv_of_le hL (lt_of_succ h).le).A_le
  constructor
  · intro hn
    have key : ∃ m : ℤ, offG α r + 2 * k * α = (row α r).σ * (row α r).A + 2 * m ∨
        offG α r + 2 * k * α = -((row α r).σ * (row α r).A) + 2 * m := by
      obtain ⟨m, hm⟩ := nd_cases hn
      refine ⟨m, ?_⟩
      rcases Ang.sg_cases α r with e | e <;> rw [e]
      · simpa using hm
      · simpa using hm.symm
    obtain ⟨m, hm | hm⟩ := key
    · left
      by_contra hne
      refine multiple_ne hI (m := (k:ℤ) - (row α r).v) (by omega) (abs_lt.2 ⟨by omega, by omega⟩) (m - n₁) ?_
      push_cast; linarith
    · right
      by_contra hne
      refine multiple_ne hI (m := (k:ℤ) - ((row α r).u + (row α r).v)) (by omega) (abs_lt.2 ⟨by omega, by omega⟩) (m - n₂) ?_
      push_cast at s2 ⊢; linarith
  · rintro (rfl | rfl)
    · rw [s1, nd_of (by rw [hA]; exact hA1), hA]
    · rw [s2, nd_of (by rw [abs_neg, hA]; exact hA1), abs_neg, hA]

/-- Near a fixed number x the numbers x + η, η ≠ 0, are no integers. -/
theorem ev_not_int (x : ℝ) : ∀ᶠ η in 𝓝[≠] (0:ℝ), ∀ m : ℤ, x + η ≠ m := by
  have h1 : ∀ᶠ η in 𝓝[≠] (0:ℝ), η < ⌊x⌋ + 1 - x :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by linarith [Int.lt_floor_add_one x]))
  have h2 : ∀ᶠ η in 𝓝[≠] (0:ℝ), ⌈x⌉ - 1 - x < η :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds (by linarith [Int.ceil_lt_add_one x]))
  filter_upwards [h1, h2, self_mem_nhdsWithin] with η h1 h2 h3 m hm
  have a1 : m < ⌊x⌋ + 1 := by
    have : (m:ℝ) < ((⌊x⌋ + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have a2 : ⌈x⌉ - 1 < m := by
    have : ((⌈x⌉ - 1 : ℤ) : ℝ) < m := by push_cast; linarith
    exact_mod_cast this
  have a3 : (m:ℝ) ≤ x := Int.le_floor.1 (by omega)
  have a4 : x ≤ (m:ℝ) := Int.ceil_le.1 (by omega)
  exact h3 (show η = 0 by linarith)

/-- For small y ≠ 0 no two interior edges tie. -/
theorem no_ties {p : ℝ} {n : ℕ} (h : ∀ k : ℕ, 0 < k → k < n → ∀ m : ℤ, (k:ℝ) * α ≠ m) :
    ∀ᶠ η in 𝓝[≠] (0:ℝ), ∀ i j : ℕ, 0 < i → i < j → j < n → nd (p + η + 2 * i * α) ≠ nd (p + η + 2 * j * α) := by
  have h1 : ∀ᶠ η in 𝓝[≠] (0:ℝ), ∀ s ∈ Finset.range (2*n), ∀ m : ℤ, p + s * α + η ≠ m :=
    (Filter.eventually_all_finset _).2 fun s _ => ev_not_int _
  filter_upwards [h1] with η h1 i j hi hij hj he
  obtain ⟨m, hm | hm⟩ := nd_eq_cases he
  · refine h (j - i) (by omega) (by omega) (-m) ?_
    rw [Nat.cast_sub hij.le]; push_cast; linarith
  · refine h1 (i + j) (Finset.mem_range.2 (by omega)) m ?_
    push_cast; linarith

/-! ### The edges between t' and g' -/

/-- 13b_precision.tex:168-173: an edge strictly between t' and g' is no end edge of a recorded arc.  The arc of row q between such
an edge and its reflection would pass through -t' or through g', which are closer to π. -/
theorem between_not_end (hL : IsLen α Λ) {r k : ℕ} (h1 : 1 ≤ r) (h : ((r+1:ℕ):ℕ∞) ≤ Λ) (hk : 0 < k) (hkv : k < (row α r).v)
    {q : ℕ} (hq : (q:ℕ∞) ≤ Λ) : nd (-((row α r).σ * (row α r).A) + 2 * k * α) ≠ (row α q).A := by
  intro hn
  have hIr := inv_of_le hL (lt_of_succ h).le
  have hI := inv_of_le hL h
  have hIq := inv_of_le hL hq
  have hD := len_succ hL.le_half r
  have hb := nd_between hL h1 h hk hkv
  rw [hn] at hb
  have hc := hIr.c_pos
  have hcA := hIr.c_le
  have hcq := hIq.c_pos
  obtain ⟨⟨a, ha⟩, b, hb'⟩ := steps_uv hIr
  obtain ⟨⟨a', ha'⟩, -⟩ := steps_uv hIq
  have key : ∃ m : ℤ, -((row α r).σ * (row α r).A) + 2 * k * α = -((row α q).σ * (row α q).A) + 2 * m ∨
      -((row α r).σ * (row α r).A) + 2 * k * α = (row α q).σ * (row α q).A + 2 * m := by
    obtain ⟨m, hm⟩ := nd_cases hn
    refine ⟨m, ?_⟩
    rcases Ang.sg_cases α q with e | e <;> rw [e]
    · simpa using hm.symm
    · simpa using hm
  obtain ⟨m, hm | hm⟩ := key
  · have hku : k < (row α q).u := by
      by_contra hcon
      refine multiple_ne hI (m := (row α r).u + 2 * k - (row α q).u) (by omega)
        (abs_lt.2 ⟨by omega, by omega⟩) (a + 2 * m - a') ?_
      push_cast; linarith
    have hex : ∃ n : ℤ, ((row α q).A - (row α q).σ * ((row α r).σ * (row α r).A)) / 2 + (row α q).σ * k * α = n := by
      rcases Ang.sg_cases α q with e | e <;> rw [e] at hm ⊢
      · exact ⟨m, by linarith⟩
      · exact ⟨-m, by push_cast; linarith⟩
    rcases gap_u hIq hk hku hex with h5 | h5 <;> rcases Ang.sg_cases α q with e | e <;>
      rcases Ang.sg_cases α r with e' | e' <;> rw [e, e'] at h5 <;> linarith
  · obtain ⟨k', hk'⟩ : ∃ k', (row α r).v = k + k' := ⟨(row α r).v - k, by omega⟩
    have hku : k' < (row α q).u := by
      by_contra hcon
      refine multiple_ne hI (m := (row α r).u + 2 * k + (row α q).u) (by omega)
        (abs_lt.2 ⟨by omega, by omega⟩) (a + 2 * m + a') ?_
      push_cast; linarith
    rw [hk'] at hb'
    push_cast at hb'
    have hex : ∃ n : ℤ, ((row α q).A + (row α q).σ * ((row α r).σ * ((row α r).A - 2 * (row α r).c))) / 2 +
        (row α q).σ * k' * α = n := by
      rcases Ang.sg_cases α q with e | e <;> rw [e] at hm ⊢
      · exact ⟨b - m, by push_cast; linarith⟩
      · exact ⟨m - b, by push_cast; linarith⟩
    rcases gap_u hIq (by omega : 0 < k') hku hex with h5 | h5 <;> rcases Ang.sg_cases α q with e | e <;>
      rcases Ang.sg_cases α r with e' | e' <;> rw [e, e'] at h5 <;> linarith

/-- 13b_precision.tex:174-176: at such an edge (5.28) holds and nothing exits. -/
theorem between_row (hL : IsLen α Λ) {r k : ℕ} (h1 : 1 ≤ r) (h : ((r+1:ℕ):ℕ∞) ≤ Λ) (hk : 0 < k) (hkv : k < (row α r).v) :
    ∃ q : ℕ, 1 ≤ q ∧ (q:ℕ∞) ≤ Λ ∧ (row α q).A < nd (-((row α r).σ * (row α r).A) + 2 * k * α) ∧
      nd (-((row α r).σ * (row α r).A) + 2 * k * α) < (row α q).A + (row α q).c := by
  have hIr := inv_of_le hL (lt_of_succ h).le
  have hb := nd_between hL h1 h hk hkv
  have hc := hIr.c_pos
  have hcA := hIr.c_le
  obtain ⟨q, a1, a2, a3, a4⟩ := row_of hL (nd_le_one _) (show 0 < nd (-((row α r).σ * (row α r).A) + 2 * k * α) by linarith)
    fun J hJ => by
      subst hJ
      have h2 : r + 1 ≤ J := by exact_mod_cast h
      have h3 := A_anti (hL.adm (by omega : 1 ≤ J) le_rfl) (by omega : r ≤ J) le_rfl
      linarith
  refine ⟨q, a1, a2, a3, lt_of_le_of_ne a4 ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rw [(next_data hL.le_half q).1]
  exact between_not_end hL h1 h hk hkv (lt_of_succ a2).le

/-! ### The arc between the strongest edges -/

/-- The short segment V of row i ≥ 1 has length one, or it is the full arc of the row q+1 at which the triples were interchanged
last; from there on the smaller remainder is d_{q+1} and the orientation is opposite. -/
theorem switch_inv (h : α ≤ 1/2) {i : ℕ} (h1 : 1 ≤ i) : (row α i).v = 1 ∨ ∃ q : ℕ, q + 1 < i ∧
    (row α i).v = (row α q).u + 2 * (row α q).v ∧
    (∀ i', q + 1 < i' → i' ≤ i → (row α i').c = (row α (q+1)).d ∧ (row α i').σ = -(row α (q+1)).σ) ∧
    ∀ (k : ℝ) (F : ℕ → ℂ), XV α k F i = XD α k F (q+1) := by
  induction i, h1 using Nat.le_induction with
  | base => exact Or.inl rfl
  | succ i hi ih =>
    have e := row_next α hi
    by_cases hs : (row α i).d < (row α i).c
    · rw [Step.next_sw _ hs] at e
      obtain ⟨q, rfl⟩ : ∃ q, i = q + 1 := ⟨i - 1, by omega⟩
      refine Or.inr ⟨q, by omega, by rw [e]; exact len_succ h q, fun i' h2 h3 => ?_, fun k F => ?_⟩
      · obtain rfl : i' = q + 1 + 1 := by omega
        rw [e]; exact ⟨rfl, rfl⟩
      · have h5 := X_next k F hi (α := α)
        rw [ite_eq_left hs] at h5
        exact (Prod.ext_iff.1 h5).2
    · rw [Step.next_not _ hs] at e
      rcases ih with ih | ⟨q, a1, a2, a3, a4⟩
      · exact Or.inl (by rw [e]; exact ih)
      · refine Or.inr ⟨q, by omega, by rw [e]; exact a2, fun i' h2 h3 => ?_, fun k F => ?_⟩
        · rcases Nat.le_succ_iff.1 h3 with h4 | rfl
          · exact a3 i' h2 h4
          · rw [e]; exact a3 i a1 le_rfl
        · have h5 := X_next k F hi (α := α)
          rw [ite_eq_right hs] at h5
          exact (Prod.ext_iff.1 h5).2.trans (a4 k F)

/-- 13b_precision.tex:185-187: the arc between the two strongest interior edges of row r is the full arc of an earlier row q. -/
theorem run_back (hL : IsLen α Λ) {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ) :
    (row α r).u = 1 ∨ ∃ q : ℕ, Run α Λ (q+1) r ∧ (row α r).σ = (row α (q+1)).σ ∧
      (row α r).u = (row α q).u + 2 * (row α q).v := by
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact Or.inl rfl
  have e := row_next α hi
  by_cases hs : (row α i).d < (row α i).c
  · rw [Step.next_sw _ hs] at e
    rcases switch_inv hL.le_half hi with h3 | ⟨q, a1, a2, a3, a4⟩
    · exact Or.inl (by rw [e]; exact h3)
    · have hσ : (row α (i+1)).σ = (row α (q+1)).σ := by
        rw [e]; change -(row α i).σ = _; rw [(a3 i a1 le_rfl).2, neg_neg]
      refine Or.inr ⟨q, ⟨by omega, h2, by rw [e]; exact (a3 i a1 le_rfl).1, fun i' h3 h4 => a3 i' h3 (by omega),
        Or.inl ⟨hσ, fun k F => ?_⟩⟩, hσ, by rw [e]; exact a2⟩
      have h5 := X_next k F hi (α := α)
      rw [ite_eq_left hs] at h5
      exact (Prod.ext_iff.1 h5).1.trans (a4 k F)
  · rw [Step.next_not _ hs] at e
    obtain ⟨q, rfl⟩ : ∃ q, i = q + 1 := ⟨i - 1, by omega⟩
    have hσ : (row α (q+1+1)).σ = (row α (q+1)).σ := by rw [e]
    refine Or.inr ⟨q, ⟨by omega, h2, by rw [e], fun i' h3 h4 => by omega, Or.inl ⟨hσ, fun k F => ?_⟩⟩, hσ,
      by rw [e]; exact len_succ hL.le_half q⟩
    have h5 := X_next k F hi (α := α)
    rw [ite_eq_right hs] at h5
    exact (Prod.ext_iff.1 h5).1

end XXZ.AnnalsGibbs.TBA.Original

#print axioms XXZ.AnnalsGibbs.TBA.Original.strongest
#print axioms XXZ.AnnalsGibbs.TBA.Original.no_ties
#print axioms XXZ.AnnalsGibbs.TBA.Original.between_not_end
#print axioms XXZ.AnnalsGibbs.TBA.Original.between_row
#print axioms XXZ.AnnalsGibbs.TBA.Original.run_back
