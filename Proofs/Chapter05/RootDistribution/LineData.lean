import Original56.PlaneLaw
import AnnalsGibbs.ClaudeTBAGapC23
import AnnalsGibbs.ClaudeTBATiePV

/-!
The data that determine the line measures for Δ = cos πα < 1, and the string measure (13_matching.tex:63-87).

m is a measure on heights and centres, m_θ = `lineM m θ` its restriction to the height θ, a = πα, t_r = π(1-σ_r A_r).
Here 0 < α ≤ 1/2; the lists for 1/2 < α < 1 are those of 1-α (01_statement.tex:103-106).

* `LineEnds`: (5.30) at the exit t_J of the terminal pair of α = p/s, and m_{π-a} = 0.
* `no_exit`: no exit and no entrance has a distance to π strictly between two neighbouring widths πA_r and π(A_r+c_r) = πA_{r-1}.
* `vnum_last`: at t_J - a the strings of the first terminal type have one vertex and those of the second none; at t_J + a the
  other way round (l. 82-83).
* `str_jumps`, `str_ends`: the string measure Σ_{θ_{j,k}=θ} ρ_j dx satisfies the same equations (l. 70-77, 82-87).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original
open Lim Seg Plane Ang Species
open Axis (Cyl mC)

variable {α : ℝ} {J : ℕ} {Λ : ℕ∞} {ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ} {m : Measure (Circ × ℝ)}

/-- (5.30) and the edge π at a rational angle: m_{t_J-a} = ρ₊ dx, m_{t_J+a} = ρ₋ dx, m_{π-a} = 0. -/
structure LineEnds (α : ℝ) (J : ℕ) (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) (m : Measure (Circ × ℝ)) : Prop where
  up : lineM m ((tU α J - π*α : ℝ) : Circ) = Plane.dens (ρ J)
  low : lineM m ((tU α J + π*α : ℝ) : Circ) = Plane.dens τ
  pi : lineM m ((π - π*α : ℝ) : Circ) = 0

/-! ### Widths and exits -/

/-- A_1 + c_1 = 1 and A_r + c_r = A_{r-1} for r ≥ 2. -/
theorem width_sum (α : ℝ) {r : ℕ} (h1 : 1 ≤ r) :
    r = 1 ∧ (row α r).A + (row α r).c = 1 ∨ 2 ≤ r ∧ (row α r).A + (row α r).c = (row α (r-1)).A := by
  rcases h1.eq_or_lt with rfl | h2
  · left
    refine ⟨rfl, ?_⟩
    change 1 - α + α = 1
    ring
  · right
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    exact ⟨by omega, A_pred α (show 1 ≤ k+1 by omega)⟩

theorem width_range (hL : IsLen α Λ) {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ) : 0 < (row α r).A ∧ (row α r).A < 1 := by
  have hd := Species.data hL (.U r) (Species.idx_mem (show (Species.U r).mem Λ from ⟨h1, h2⟩))
  exact ⟨hd.wid_pos, hd.wid_lt⟩

/-- The distance of the exit and of the entrance of a type i to π is πA_i. -/
theorem exit_dist (hL : IsLen α Λ) {i : Species} (hi : i.mem Λ) {ς : ℝ} (hς : ς = 1 ∨ ς = -1) :
    dpi (ς * exitH α i) = π * (row α i.idx).A := by
  have hd := Species.data hL i (Species.idx_mem hi)
  have hw : i.wid α = (row α i.idx).A := by
    cases i with
    | U j => rfl
    | V j => exact last_wid hL hi
  have h1 : dpi (exitH α i) = π * i.wid α := dpi_tie hd.wid_pos.le hd.wid_lt.le (Species.sg_cases i)
  rw [← hw]
  rcases hς with rfl | rfl
  · rw [one_mul, h1]
  · rw [neg_one_mul, dpi_neg, h1]

/-- **No exit and no entrance lies strictly between two neighbouring widths** (13_matching.tex:74-77): the edges π + s with
πA_r < s < π(A_r + c_r). -/
theorem no_exit (hL : IsLen α Λ) {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ) {s : ℝ} (h3 : π * (row α r).A < s)
    (h4 : s < π * ((row α r).A + (row α r).c)) {i : Species} (hi : i.mem Λ) {ς : ℝ} (hς : ς = 1 ∨ ς = -1) :
    ((ς * exitH α i : ℝ) : Circ) ≠ ((π + s : ℝ) : Circ) := by
  intro h
  have hπ := Real.pi_pos
  obtain ⟨n, hn⟩ := coe_iff.1 h
  obtain ⟨hi1, hi2⟩ := Species.idx_mem hi
  have hs0 : 0 < s := (mul_pos hπ (width_range hL h1 h2).1).trans h3
  have hs1 : s ≤ π := by
    refine h4.le.trans ?_
    rcases width_sum α h1 with ⟨-, h⟩ | ⟨h5, h⟩
    · rw [h, mul_one]
    · rw [h]
      have h6 := (width_range hL (show 1 ≤ r-1 by omega) (le_trans (by exact_mod_cast Nat.sub_le r 1) h2)).2
      nlinarith
  have e1 : s = π * (row α i.idx).A := by
    rw [← exit_dist hL hi hς, hn, show π + s + n * (2*π) = π + s + 2 * π * n by ring,
      dpi_offset (by rwa [abs_of_pos hs0]), abs_of_pos hs0]
  rcases lt_or_ge i.idx r with h5 | h5
  · rcases width_sum α h1 with ⟨h6, -⟩ | ⟨h6, h7⟩
    · omega
    rw [h7] at h4
    have h8 : (row α (r-1)).A ≤ (row α i.idx).A := by
      rcases (show i.idx ≤ r-1 by omega).eq_or_lt with h9 | h9
      · rw [h9]
      · exact (hL.A_strict hi1 h9 (le_trans (by exact_mod_cast Nat.sub_le r 1) h2)).le
    have := mul_le_mul_of_nonneg_left h8 hπ.le
    linarith
  · have h8 : (row α i.idx).A ≤ (row α r).A := by
      rcases h5.eq_or_lt with h9 | h9
      · rw [h9]
      · exact (hL.A_strict h1 h9 hi2).le
    have := mul_le_mul_of_nonneg_left h8 hπ.le
    linarith

/-! ### The string measure -/

/-- **The string measure satisfies (5.29)**, its reflection, and has equal lines where the comparison is unchanged
(13_matching.tex:70-77). -/
theorem str_jumps (hL : IsLen α Λ) (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) : Jumps α Λ ρ ((Plane.target α Λ ρ τ).map Prod.swap) := by
  refine ⟨fun θ => ?_, fun r h1 h2 => ?_, fun r h1 h2 s h3 h4 => ?_⟩
  · have h := line_refl (mC_refl (cylT_refl α Λ ρ τ)) θ
    rwa [mC_cylT] at h
  · rw [AddCircle.coe_sub, AddCircle.coe_add]
    exact (str_jump hL ρ τ h1 h2).1
  · have h := str_flat (α := α) (Λ := Λ) ρ τ (ϑ := ((π + s : ℝ) : Circ))
      (fun i hi h => no_exit hL h1 h2 h3 h4 hi (Or.inl rfl) (by rw [one_mul]; exact h))
      (fun i hi h => no_exit hL h1 h2 h3 h4 hi (Or.inr rfl) (by rw [neg_one_mul]; exact h))
    rw [← AddCircle.coe_sub, ← AddCircle.coe_add, add_sub_assoc, add_assoc] at h
    exact h

/-- At most one vertex of the terminal pair lies at a height of the grid π ℤ/s. -/
theorem pair_le (hJ : Complete α J) (n : ℤ) :
    vnum α (.U J) ((π * n / ((row α J).u + (row α J).v : ℕ) : ℝ) : Circ) +
      vnum α (.V J) ((π * n / ((row α J).u + (row α J).v : ℕ) : ℝ) : Circ) ≤ 1 := by
  obtain ⟨k, hk | hk⟩ := grid_cover hJ n
  · obtain ⟨-, h1, h2⟩ := last_arcs hJ k
    rw [hk, h1, h2]; omega
  · rw [hk, (last_arcs hJ k).1]

/-- t_J ± a are points of the grid π ℤ/s. -/
theorem exit_grid (hJ : Complete α J) : ∃ k l : ℤ,
    exitH α (.U J) - π*α = π * k / ((row α J).u + (row α J).v : ℕ) ∧
    exitH α (.U J) + π*α = π * l / ((row α J).u + (row α J).v : ℕ) := by
  obtain ⟨hc, p, hp, -, -⟩ := hJ.rational
  have hs1 := period_pos hJ
  have e : exitH α (.U J) = π * (1 - (row α J).σ * (row α J).c) := by rw [hJ.c_eq]; rfl
  set s := (row α J).u + (row α J).v with hs
  have hs0 : (s:ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  rw [e, hc]
  rcases Plane.sg_cases α J with h | h <;> rw [h, hp]
  · exact ⟨s - 1 - p, s - 1 + p, by push_cast; field_simp, by push_cast; field_simp⟩
  · exact ⟨s + 1 - p, s + 1 + p, by push_cast; field_simp; ring, by push_cast; field_simp; ring⟩

/-- **The last two arcs at ±t_J** (13_matching.tex:82-83): one string vertex of the first terminal type and none of the second at
t_J - a, none of the first and one of the second at t_J + a. -/
theorem vnum_last (hJ : Complete α J) :
    (vnum α (.U J) ((tU α J - π*α : ℝ) : Circ) = 1 ∧ vnum α (.V J) ((tU α J - π*α : ℝ) : Circ) = 0) ∧
      vnum α (.U J) ((tU α J + π*α : ℝ) : Circ) = 0 ∧ vnum α (.V J) ((tU α J + π*α : ℝ) : Circ) = 1 := by
  have hL := hJ.isLen
  have m1 : (Species.U J).mem (J:ℕ∞) := ⟨hJ.one_le, le_rfl⟩
  have m2 : (Species.V J).mem (J:ℕ∞) := ⟨hJ.one_le, rfl⟩
  have e : tU α J = exitH α (.U J) := rfl
  have ne : ((exitH α (.V J) : ℝ) : Circ) ≠ ((exitH α (.U J) : ℝ) : Circ) := fun h =>
    absurd (exit_inj hL m2 m1 h) (by simp)
  have ne' : ((-exitH α (.U J) : ℝ) : Circ) ≠ ((exitH α (.U J) : ℝ) : Circ) := by rwa [← exit_pair hJ]
  have h3 : ((-exitH α (.V J) : ℝ) : Circ) = ((exitH α (.U J) : ℝ) : Circ) := by
    rw [AddCircle.coe_neg, exit_pair hJ, AddCircle.coe_neg, neg_neg]
  have h1 := vnum_step α (.U J) ((exitH α (.U J) : ℝ) : Circ)
  have h2 := vnum_step α (.V J) ((exitH α (.U J) : ℝ) : Circ)
  rw [ite_eq_right ne', ite_eq_left rfl, ← AddCircle.coe_sub, ← AddCircle.coe_add] at h1
  rw [ite_eq_left h3, ite_eq_right ne, ← AddCircle.coe_sub, ← AddCircle.coe_add] at h2
  obtain ⟨k, l, hk, hl⟩ := exit_grid hJ
  have h4 := pair_le hJ k
  have h5 := pair_le hJ l
  rw [← hk] at h4
  rw [← hl] at h5
  rw [e]
  omega

/-- A height with one vertex of the type i and no other vertex has the density of i. -/
theorem strings_single (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) {i : Species} (hi : i.mem Λ) {θ : Circ} (h1 : vnum α i θ = 1)
    (h0 : ∀ i' : Species, i'.mem Λ → i' ≠ i → vnum α i' θ = 0) :
    lineM ((Plane.target α Λ ρ τ).map Prod.swap) θ = Plane.dens (spd ρ τ i) := by
  rw [lineM_strings]
  refine Measure.ext fun s hs => ?_
  rw [Measure.sum_apply _ hs, tsum_eq_single ⟨i, hi⟩ fun i' hi' => ?_]
  · rw [h1, Nat.cast_one, one_smul]
  · rw [h0 i'.1 i'.2 fun h => hi' (Subtype.ext h), Nat.cast_zero, zero_smul]
    rfl

/-- **The string measure satisfies (5.30) and vanishes at π - a** (13_matching.tex:79-87), α = p/s. -/
theorem str_ends (hJ : Complete α J) (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) : LineEnds α J ρ τ (strJ α J ρ τ) := by
  have hL := hJ.isLen
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := vnum_last hJ
  have h0 : ∀ i : Species, i.mem (J:ℕ∞) → i ≠ .U J → i ≠ .V J →
      vnum α i ((tU α J - π*α : ℝ) : Circ) = 0 ∧ vnum α i ((tU α J + π*α : ℝ) : Circ) = 0 := by
    intro i hi n1 n2
    cases i with
    | U j =>
      have h1 : j ≤ J := by exact_mod_cast hi.2
      have h2 : j < J := lt_of_le_of_ne h1 fun h => n1 (by rw [h])
      have h3 := (ordinary_edge hJ hi.1 h2 (Or.inl rfl)).2
      rw [one_mul, ← AddCircle.coe_sub, ← AddCircle.coe_add] at h3
      exact h3
    | V j =>
      have h1 : j = J := by exact_mod_cast hi.2
      exact absurd (by rw [h1]) n2
  refine ⟨?_, ?_, ?_⟩
  · refine strings_single ρ τ (i := .U J) ⟨hJ.one_le, le_rfl⟩ a1 fun i hi h => ?_
    by_cases h2 : i = .V J
    · rw [h2, a2]
    · exact (h0 i hi h h2).1
  · refine strings_single ρ τ (i := .V J) ⟨hJ.one_le, rfl⟩ a4 fun i hi h => ?_
    by_cases h2 : i = .U J
    · rw [h2, a3]
    · exact (h0 i hi h2 h).2
  · rw [AddCircle.coe_sub]
    exact (str_pi hL ρ τ).1

#print axioms no_exit
#print axioms str_jumps
#print axioms str_ends

end XXZ.AnnalsGibbs.TBA.Original
end
