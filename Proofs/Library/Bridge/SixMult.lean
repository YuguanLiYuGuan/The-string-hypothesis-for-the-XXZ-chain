import AnnalsGibbs.ClaudeTBAFrac
import AnnalsGibbs.ClaudeTBAAsgA

/-!
How often the strings of one type meet the end heights of another type, 13b_precision.tex:312-318 with `eq:axisjump`, `eq:jump`
and `eq:terminal`.

The height of the last member of a string of type j and the height after it occur equally often in the strings of every other
type, except for the two types of the last row of a finite table, where the first of the two heights occurs in the strings of the
type j only.

Main results: `mult_axis`, `mult_plane`, `mult_last`, `no_partner_of_lt`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Function ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Asg Raw

/-- On an arithmetic progression x+s, …, x+us the numbers of terms equal to y and to y+s differ only at the
two ends. -/
theorem count_diff {Z : Type*} [AddCommGroup Z] [DecidableEq Z] (x s y : Z) (u : ℕ) :
    ((({k ∈ Finset.Icc 1 u | x + k • s = y} : Finset ℕ).card : ℤ) -
      ({k ∈ Finset.Icc 1 u | x + k • s = y + s} : Finset ℕ).card) =
      (if x + u • s = y then 1 else 0) - if x = y then 1 else 0 := by
  induction u with
  | zero => simp
  | succ u ih =>
    have e : Finset.Icc 1 (u+1) = insert (u+1) (Finset.Icc 1 u) := by ext k; simp; omega
    have hn : ∀ p : ℕ → Prop, [DecidablePred p] → u+1 ∉ {k ∈ Finset.Icc 1 u | p k} := fun p _ => by simp
    have h2 : x + (u+1) • s = y + s ↔ x + u • s = y := by rw [succ_nsmul, ← add_assoc, add_left_inj]
    rw [e, Finset.filter_insert, Finset.filter_insert]
    simp only [h2]
    split_ifs at ih ⊢ <;> simp_all <;> omega

open Classical in
/-- For Δ ≥ 1 the strings of type i meet the heights (j-1)t and (j+1)t equally often, except that a string of
type j meets the first height once and the second not at all; this gives the density of the type j from the
line masses, `eq:axisjump`. -/
theorem mult_axis {t : ℝ} (ht : 0 < t) (i : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (mult (fun j : ℕ => j) (axisH t) i {((j:ℝ) - 1) * t} : ℤ) -
      mult (fun j : ℕ => j) (axisH t) i {((j:ℝ) + 1) * t} = if i = j then 1 else 0 := by
  have h := count_diff (-((i:ℝ) + 1) * t) (2*t) (((j:ℝ) - 1) * t) i
  have e : ∀ k : ℕ, axisH t i k = -((i:ℝ) + 1) * t + k • (2*t) := fun k => by
    rw [axisH, nsmul_eq_mul]; ring
  have e2 : ((j:ℝ) - 1) * t + 2*t = ((j:ℝ) + 1) * t := by ring
  have h1 : (-((i:ℝ) + 1) * t + i • (2*t) = ((j:ℝ) - 1) * t) ↔ i = j := by
    rw [nsmul_eq_mul, show -((i:ℝ) + 1) * t + i * (2*t) = ((i:ℝ) - 1) * t by ring, mul_left_inj' ht.ne',
      sub_left_inj, Nat.cast_inj]
  have h2 : ¬ (-((i:ℝ) + 1) * t = ((j:ℝ) - 1) * t) := by
    rw [mul_left_inj' ht.ne']
    have : (1:ℝ) ≤ j := by exact_mod_cast hj
    have : (0:ℝ) ≤ i := Nat.cast_nonneg i
    intro h; linarith
  rw [e2, ite_eq_right h2, sub_zero] at h
  simp only [h1] at h
  unfold mult
  simp only [mem_singleton_iff, e]
  exact_mod_cast h

section Table
open Plane
variable {α : ℝ} {K : ℕ∞}

/-- The offsets σ_i A_i of the types of one table are different. -/
theorem offset_inj (hL : IsLen α K) {i j : Species} (hi : i.mem K) (hj : j.mem K)
    (h : i.sg α * i.wid α = j.sg α * j.wid α) : i = j := by
  have key : ∀ {i j : ℕ}, 1 ≤ i → 1 ≤ j → (i:ℕ∞) ≤ K → (j:ℕ∞) ≤ K → (row α i).A = (row α j).A → i = j := by
    intro i j a b c d e
    rcases lt_trichotomy i j with h | h | h
    · exact absurd e (hL.A_strict a h d).ne'
    · exact h
    · exact absurd e (hL.A_strict b h c).ne
  have hdat : ∀ {i : Species}, i.mem K → Species.Data α i := fun {i} hi => Species.data hL i (Species.idx_mem hi)
  have hw : i.wid α = j.wid α := by
    have := congrArg abs h
    rwa [abs_mul, abs_mul, i.sg_abs, j.sg_abs, one_mul, one_mul, abs_of_pos (hdat hi).wid_pos,
      abs_of_pos (hdat hj).wid_pos] at this
  have hs : i.sg α = j.sg α := by rw [hw] at h; exact mul_right_cancel₀ (hdat hj).wid_pos.ne' h
  have hlast : ∀ {k : ℕ}, 1 ≤ k → (k:ℕ∞) = K → (row α k).c = (row α k).A := fun {k} _ h2 => by
    have := (hL.last k h2.symm).2
    unfold Step.d at this; linarith
  have hne : ∀ k, (row α k).σ ≠ -(row α k).σ := fun k h => by
    rcases sg_cases α k with h1 | h1 <;> rw [h1] at h <;> norm_num at h
  cases i with
  | U i => cases j with
    | U j => rw [key hi.1 hj.1 hi.2 hj.2 hw]
    | V j =>
      have e : (row α i).A = (row α j).A := hw.trans (hlast hj.1 hj.2)
      obtain rfl := key hi.1 hj.1 hi.2 hj.2.le e
      exact absurd hs (hne i)
  | V i => cases j with
    | U j =>
      have e : (row α i).A = (row α j).A := (hlast hi.1 hi.2).symm.trans hw
      obtain rfl := key hi.1 hj.1 hi.2.le hj.2 e
      exact absurd hs.symm (hne i)
    | V j =>
      have : (i:ℕ∞) = j := hi.2.trans hj.2.symm
      rw [show i = j by exact_mod_cast this]

open Classical in
/-- For 0 < Δ < 1 the strings of type i meet the last vertex of a string of type j and the vertex after it
equally often, with two exceptions: the type j itself has the first vertex and not the second, and for the
last pair the other type has the second vertex and not the first.  This gives the densities from the line
masses, `eq:jump` and `eq:terminal`. -/
theorem mult_plane (hL : IsLen α K) {i j : Species} (hi : i.mem K) (hj : j.mem K) :
    (mult (Species.len α) (fun i k => ((angle α i k : ℝ) : Circ)) i {((angle α j (j.len α) : ℝ) : Circ)} : ℤ) -
      mult (Species.len α) (fun i k => ((angle α i k : ℝ) : Circ)) i {((angle α j (j.len α + 1 : ℕ) : ℝ) : Circ)} =
      (if i = j then 1 else 0) - if i.sg α * i.wid α + j.sg α * j.wid α = 0 then 1 else 0 := by
  have hdat : ∀ {i : Species}, i.mem K → Species.Data α i := fun {i} hi => Species.data hL i (by
    cases i with
    | U j => exact hi
    | V j => exact ⟨hi.1, hi.2.le⟩)
  have hb : ∀ {i : Species}, i.mem K → |i.sg α * i.wid α| < 1 := fun {i} hi => by
    rw [abs_mul, i.sg_abs, one_mul, abs_of_pos (hdat hi).wid_pos]; exact (hdat hi).wid_lt
  have hπ := Real.pi_pos
  have e : ∀ (i : Species) (k : ℕ), ((angle α i k : ℝ) : Circ) =
      ((angle α i 0 : ℝ) : Circ) + k • ((2 * (π*α) : ℝ) : Circ) := fun i k => by
    rw [← AddCircle.coe_nsmul, ← AddCircle.coe_add]
    congr 1
    unfold angle
    rw [nsmul_eq_mul]; push_cast; ring
  have h := count_diff ((angle α i 0 : ℝ) : Circ) ((2 * (π*α) : ℝ) : Circ) ((angle α j (j.len α) : ℝ) : Circ) (i.len α)
  have e2 : ((angle α j (j.len α) : ℝ) : Circ) + ((2 * (π*α) : ℝ) : Circ) = ((angle α j (j.len α + 1 : ℕ) : ℝ) : Circ) := by
    rw [e j (j.len α + 1), e j (j.len α), succ_nsmul, add_assoc]
  -- the last vertex of the type i lies at t_i - a modulo 2π
  have e3 : ∀ i : Species, ∃ m : ℤ, angle α i (i.len α) = π * (1 - i.sg α * i.wid α) - π*α - 2 * π * m := fun i => by
    obtain ⟨m, hm⟩ := i.phase_int (α := α)
    refine ⟨m, ?_⟩
    unfold Species.phase at hm; unfold angle
    linear_combination -2 * hm
  have h1 : (((angle α i 0 : ℝ) : Circ) + i.len α • ((2 * (π*α) : ℝ) : Circ) = ((angle α j (j.len α) : ℝ) : Circ)) ↔ i = j := by
    rw [← e i (i.len α)]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    obtain ⟨m, hm⟩ := e3 i
    obtain ⟨m', hm'⟩ := e3 j
    rw [hm, hm', ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
    obtain ⟨q, hq⟩ := h
    rw [zsmul_eq_mul] at hq
    have h5 : j.sg α * j.wid α - i.sg α * i.wid α = ((2 * (q + m - m') : ℤ) : ℝ) := by
      refine mul_left_cancel₀ hπ.ne' ?_
      push_cast; linear_combination -hq
    have h6 := abs_lt.1 (hb hi)
    have h7 := abs_lt.1 (hb hj)
    have h8 : (2 * (q + m - m') : ℤ) < 2 := by exact_mod_cast (h5 ▸ (by linarith) : ((2 * (q + m - m') : ℤ) : ℝ) < 2)
    have h9 : (-2 : ℤ) < 2 * (q + m - m') := by exact_mod_cast (h5 ▸ (by linarith) : (-2:ℝ) < ((2 * (q + m - m') : ℤ) : ℝ))
    have h10 : 2 * (q + m - m') = 0 := by omega
    rw [h10, Int.cast_zero, sub_eq_zero] at h5
    exact offset_inj hL hi hj h5.symm
  have h2 : (((angle α i 0 : ℝ) : Circ) = ((angle α j (j.len α) : ℝ) : Circ)) ↔ i.sg α * i.wid α + j.sg α * j.wid α = 0 := by
    obtain ⟨m', hm'⟩ := e3 j
    have h0 : angle α i 0 = -(π * (1 - i.sg α * i.wid α)) - π*α := by unfold angle; push_cast; ring
    rw [hm', h0, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    constructor
    · rintro ⟨q, hq⟩
      rw [zsmul_eq_mul] at hq
      have h5 : i.sg α * i.wid α + j.sg α * j.wid α = ((2 * (q - m' + 1) : ℤ) : ℝ) := by
        refine mul_left_cancel₀ hπ.ne' ?_
        push_cast; linear_combination -hq
      have h6 := abs_lt.1 (hb hi)
      have h7 := abs_lt.1 (hb hj)
      have h8 : (2 * (q - m' + 1) : ℤ) < 2 := by exact_mod_cast (h5 ▸ (by linarith) : ((2 * (q - m' + 1) : ℤ) : ℝ) < 2)
      have h9 : (-2 : ℤ) < 2 * (q - m' + 1) := by exact_mod_cast (h5 ▸ (by linarith) : (-2:ℝ) < ((2 * (q - m' + 1) : ℤ) : ℝ))
      have h10 : 2 * (q - m' + 1) = 0 := by omega
      rw [h10, Int.cast_zero] at h5
      exact h5
    · intro h5
      refine ⟨m' - 1, ?_⟩
      rw [zsmul_eq_mul]
      push_cast; linear_combination -π * h5
  rw [e2] at h
  have h3 : ∀ y : Circ, mult (Species.len α) (fun i k => ((angle α i k : ℝ) : Circ)) i {y} =
      ({k ∈ Finset.Icc 1 (i.len α) | ((angle α i 0 : ℝ) : Circ) + k • ((2 * (π*α) : ℝ) : Circ) = y} :
        Finset ℕ).card := fun y => by
    unfold mult
    congr 1
    ext k
    simp only [Finset.mem_filter, mem_singleton_iff]
    rw [e i k]
  simp only [h1, h2] at h
  rw [h3, h3]
  convert h using 2

/-- The distance from π as a function on the circle. -/
def dC : Circ → ℝ := Function.Periodic.lift (f := dpi) (c := 2*π) fun x => by
  have := dpi_shift x 1
  rwa [Int.cast_one, mul_one] at this

theorem dC_coe (x : ℝ) : dC (x : Circ) = dpi x := rfl

/-! ### The line masses for the two types of the last row -/

/-- The types of the last row have the smallest offset. -/
theorem wid_min (hL : IsLen α K) {i j : Species} (hi : i.mem K) (hjK : (j.idx : ℕ∞) = K) : j.wid α ≤ i.wid α := by
  have hJ : Complete α j.idx := (hjK ▸ hL : IsLen α (j.idx : ℕ∞)).complete
  have hA : (row α j.idx).A = (row α j.idx).c := sub_eq_zero.1 hJ.d_last
  have e1 : j.wid α = (row α j.idx).A := by
    cases j with
    | U l => rfl
    | V l => exact hA.symm
  rw [e1]
  cases i with
  | U l =>
    have hl : (l:ℕ∞) ≤ j.idx := hjK ▸ hi.2
    rcases (Nat.cast_le.1 hl).lt_or_eq with h | h
    · exact (hL.A_strict hi.1 h hjK.le).le
    · rw [← h]; rfl
  | V l =>
    have hl : l = j.idx := by exact_mod_cast hi.2.trans hjK.symm
    rw [hA, ← hl]; rfl

/-- The last vertices of two different types are different. -/
theorem end_inj (hL : IsLen α K) {i j : Species} (hi : i.mem K) (hj : j.mem K)
    (h : ((angle α i (i.len α) : ℝ) : Circ) = ((angle α j (j.len α) : ℝ) : Circ)) : i = j := by
  have hπ := Real.pi_pos
  have hb : ∀ {i : Species}, i.mem K → |i.sg α * i.wid α| < 1 := fun {i} hi => by
    have hd := Species.data hL i (Species.idx_mem hi)
    rw [abs_mul, i.sg_abs, one_mul, abs_of_pos hd.wid_pos]; exact hd.wid_lt
  have e3 : ∀ i : Species, ∃ m : ℤ, angle α i (i.len α) = π * (1 - i.sg α * i.wid α) - π*α - 2 * π * m := fun i => by
    obtain ⟨m, hm⟩ := i.phase_int (α := α)
    refine ⟨m, ?_⟩
    unfold Species.phase at hm; unfold angle
    linear_combination -2 * hm
  obtain ⟨m, hm⟩ := e3 i
  obtain ⟨m', hm'⟩ := e3 j
  rw [hm, hm', ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨q, hq⟩ := h
  rw [zsmul_eq_mul] at hq
  have h5 : j.sg α * j.wid α - i.sg α * i.wid α = ((2 * (q + m - m') : ℤ) : ℝ) := by
    refine mul_left_cancel₀ hπ.ne' ?_
    push_cast; linear_combination -hq
  have h6 := abs_lt.1 (hb hi)
  have h7 := abs_lt.1 (hb hj)
  have h8 : (2 * (q + m - m') : ℤ) < 2 := by exact_mod_cast (h5 ▸ (by linarith) : ((2 * (q + m - m') : ℤ) : ℝ) < 2)
  have h9 : (-2 : ℤ) < 2 * (q + m - m') := by exact_mod_cast (h5 ▸ (by linarith) : (-2:ℝ) < ((2 * (q + m - m') : ℤ) : ℝ))
  have h10 : 2 * (q + m - m') = 0 := by omega
  rw [h10, Int.cast_zero, sub_eq_zero] at h5
  exact offset_inj hL hi hj h5.symm

open Classical in
/-- **`eq:terminal`**: for a type j of the last row, the height of its last vertex occurs in the strings of the type j only,
and once.  Hence the mass of this line is ∫ρ_j, and m_j = |R(θ_{j,u})| counts the strings of the type j. -/
theorem mult_last (hL : IsLen α K) {i j : Species} (hi : i.mem K) (hj : j.mem K) (hjK : (j.idx : ℕ∞) = K) :
    mult (Species.len α) (fun i k => ((angle α i k : ℝ) : Circ)) i {((angle α j (j.len α) : ℝ) : Circ)} =
      if i = j then 1 else 0 := by
  have hπ := Real.pi_pos
  have hdat : ∀ {i : Species}, i.mem K → Species.Data α i := fun {i} hi => Species.data hL i (Species.idx_mem hi)
  have hE : ∀ (i : Species) (k : ℕ), dC (((angle α i k : ℝ) : Circ) + ((π*α : ℝ) : Circ)) =
      dpi (-(π * (1 - i.sg α * i.wid α)) + 2 * π * ((0:ℤ):ℝ) + 2 * k * (π * α)) := fun i k => by
    rw [← AddCircle.coe_add, dC_coe]; congr 1; unfold angle; push_cast; ring
  have h5 : ∀ {i : Species}, i.mem K → dpi (-(π * (1 - i.sg α * i.wid α)) + 2 * π * ((0:ℤ):ℝ)) = π * i.wid α := fun {i} hi => by
    rw [dpi_shift, dpi_neg, dpi_tie (hdat hi).wid_pos.le (hdat hi).wid_lt.le i.sg_cases]
  have key : ∀ k, 1 ≤ k → k ≤ i.len α → ((angle α i k : ℝ) : Circ) = ((angle α j (j.len α) : ℝ) : Circ) →
      i = j ∧ k = i.len α := fun k hk hk' h => by
    have hk2 : k = i.len α := by
      by_contra hne
      have h6 := ((hdat hi).tiedArc 0).inside k hk (lt_of_le_of_ne hk' hne)
      rw [← hE i k, h, hE j, ((hdat hj).tiedArc 0).tied, h5 hi, h5 hj] at h6
      exact absurd (lt_of_mul_lt_mul_left h6 hπ.le) (not_lt.2 (wid_min hL hi hjK))
    exact ⟨end_inj hL hi hj (hk2 ▸ h), hk2⟩
  unfold mult
  split_ifs with hij
  · subst hij
    refine Finset.card_eq_one.2 ⟨i.len α, ?_⟩
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, mem_singleton_iff]
    exact ⟨fun h => (key k h.1.1 h.1.2 h.2).2, fun h => by rw [h]; exact ⟨⟨((hdat hi).tiedArc 0).pos, le_rfl⟩, rfl⟩⟩
  · refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun k => ?_)
    simp only [Finset.mem_filter, Finset.mem_Icc, mem_singleton_iff]
    exact fun h => hij (key k h.1.1 h.1.2 h.2).1

/-- The exceptional term of `mult_plane` occurs for the two types of the last row only. -/
theorem no_partner_of_lt (hL : IsLen α K) {i j : Species} (hi : i.mem K) (hj : j.mem K) (hjK : (j.idx : ℕ∞) < K) :
    i.sg α * i.wid α + j.sg α * j.wid α ≠ 0 := by
  have hdat : ∀ {i : Species}, i.mem K → Species.Data α i := fun {i} hi => Species.data hL i (Species.idx_mem hi)
  intro h
  have hw : i.wid α = j.wid α := by
    have h1 : |i.sg α * i.wid α| = |j.sg α * j.wid α| := by rw [eq_neg_of_add_eq_zero_left h, abs_neg]
    rwa [abs_mul, abs_mul, i.sg_abs, j.sg_abs, one_mul, one_mul, abs_of_pos (hdat hi).wid_pos,
      abs_of_pos (hdat hj).wid_pos] at h1
  cases j with
  | V l => exact absurd hj.2 (ne_of_lt hjK)
  | U l =>
    have hi2 := (Species.idx_mem hi).2
    have key : i.idx = l := by
      cases i with
      | U l' =>
        change l' = l
        rcases lt_trichotomy l' l with h1 | h1 | h1
        · exact absurd hw (hL.A_strict hi.1 h1 hj.2).ne'
        · exact h1
        · exact absurd hw (hL.A_strict hj.1 h1 hi.2).ne
      | V l' =>
        have h1 : l < l' := by exact_mod_cast hi.2 ▸ hjK
        have hJ : Complete α l' := (hi.2 ▸ hL : IsLen α (l' : ℕ∞)).complete
        have hA : (row α l').A = (row α l').c := sub_eq_zero.1 hJ.d_last
        exact absurd (hA.trans hw) (hL.A_strict hj.1 h1 hi.2.le).ne
    cases i with
    | U l' =>
      obtain rfl : l' = l := key
      have h1 := (hdat hi).wid_pos
      rcases (Species.U l').sg_cases (α := α) with h2 | h2 <;> rw [h2] at h <;> linarith
    | V l' =>
      obtain rfl : l' = l := key
      exact absurd hi.2 (ne_of_lt hjK)

end Table

#print axioms mult_axis
#print axioms mult_plane
#print axioms mult_last
#print axioms no_partner_of_lt

end XXZ.AnnalsGibbs.TBA.Bridge.Six
