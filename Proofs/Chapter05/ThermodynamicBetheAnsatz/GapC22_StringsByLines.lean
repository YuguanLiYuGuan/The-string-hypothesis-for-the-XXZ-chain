import AnnalsGibbs.ClaudeTBAGapC21
import AnnalsGibbs.ClaudeTBAGapC4
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
Determination of the line measures at irrational angles by the differences on the orbits (13_matching.tex:89-105).

Let the potential of a finite measure μ on the cylinder, invariant under conjugation, satisfy (5.3) in all rows, and let μ_θ be
its restriction to the height θ.  The proof of the paper is carried out step by step.

* `closer_bounded`, `exits_finite`: outside a neighbourhood of π the first closer edge in each direction occurs within a bounded
  number of steps, and only finitely many types have their exit there.
* `line_flat`, `line_step`: at every edge ϑ ≠ π the difference μ_{ϑ-a} - μ_{ϑ+a} is that of the strings.
* `delta_step`: Δ_{ϑ-a} = Δ_{ϑ+a} for ϑ ≠ π, where Δ_θ = μ_θ - μ_θ^str is a signed measure on the line.
* `delta_sum`: the phases of an orbit are distinct (`orbit_inj`), hence Σ ‖Δ_θ‖_TV ≤ ν + Σ_j u_j ∫ρ_j on every orbit.
* `lines_agree`: Δ_θ is constant on an infinite tail of the orbit, hence zero, for every θ.
* `strings_by_lines`: with the mass ν = Σ_j u_j ∫ρ_j positivity leaves nothing off the lines of the strings.

`closer_bounded` and `exits_finite` are the statements of l. 90-93.  The comparison at an edge π + s does not need them: either
|s| = πA_r, where `line_jump` gives the exit or entrance of the row r, or |s| lies strictly between πA_{r+1} and πA_r
(`exists_row`), where `line_flat` applies.  The lines contain the points x = 0, which the text omits until l. 104.  "(5.3) in all
rows" is the premise `DRow`: (5.3) together with the decay and the continuity of the transform of X_{D_r}, which concern the hole
densities only (`dRow`).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Seg Species Raw

variable {α : ℝ} {Λ : ℕ∞} {H T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ} {μ : Measure Cyl}

/-! ### Closer edges and exits outside a neighbourhood of π -/

/-- The point π + s + δ is closer to π than π + s if δ has the opposite sign and |δ| < 2|s|. -/
theorem dpi_closer {s δ : ℝ} (hs : |s| ≤ π) (hδ : s * δ < 0) (h : |δ| < 2 * |s|) (n : ℤ) :
    dpi (π + s + 2 * π * n + δ) < |s| := by
  have h1 : |s + δ| < |s| := by
    rcases lt_or_ge s 0 with h2 | h2
    · have h3 : 0 < δ := by by_contra h4; nlinarith
      rw [abs_of_pos h3, abs_of_neg h2] at h
      rw [abs_of_neg h2, abs_lt]; constructor <;> linarith
    · have h3 : δ < 0 := by by_contra h4; nlinarith
      rw [abs_of_neg h3, abs_of_nonneg h2] at h
      rw [abs_of_nonneg h2, abs_lt]; constructor <;> linarith
  rw [show π + s + 2 * π * n + δ = π + (s + δ) + 2 * π * n by ring, dpi_offset (h1.le.trans hs)]
  exact h1

/-- **The first closer edge outside a neighbourhood of π** (13_matching.tex:90-92): for irrational α and ε > 0 there is N such
that every edge at distance at least ε from π has a closer edge in each direction within N steps. -/
theorem closer_bounded (hL : IsLen α ⊤) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ θ : ℝ, ε ≤ dpi θ →
    (∃ r : ℕ, 1 ≤ r ∧ r ≤ N ∧ dpi (θ + 2 * r * (π*α)) < dpi θ) ∧
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ N ∧ dpi (θ - 2 * r * (π*α)) < dpi θ := by
  have hπ := Real.pi_pos
  obtain ⟨i, hi⟩ := exists_A_lt hL (show 0 < ε / π by positivity)
  have hI := (hL.adm (show 1 ≤ i+1 by omega) le_top).inv (i+1) le_rfl
  have hu := u_pos α (i+1) (by omega)
  have hv := hI.v_pos
  have hc := hI.c_pos
  have hcA := hI.c_le
  obtain ⟨⟨m, hm⟩, ⟨k, hk⟩⟩ := Plane.phase_int α (i+1)
  rw [lt_div_iff₀ hπ] at hi
  set A := (row α (i+1)).A
  set c := (row α (i+1)).c
  set u := (row α (i+1)).u
  set v := (row α (i+1)).v
  have hA : 0 < A := hc.trans_le hcA
  have h1 : 0 < 2 * π * A := by positivity
  have h2 : 0 < 2 * π * c := by positivity
  have h3 : 2 * π * c ≤ 2 * π * A := mul_le_mul_of_nonneg_left hcA (by positivity)
  refine ⟨max u v, fun θ hθ => ?_⟩
  obtain ⟨y, n, hy, e⟩ := exists_rep (θ - π)
  have hs : |π * y| ≤ π := by rw [abs_mul, abs_of_pos hπ]; nlinarith
  have eθ : θ = π + π * y + 2 * π * n := by linear_combination e
  have ed : dpi θ = |π * y| := by rw [eθ, dpi_offset hs]
  rw [ed] at hθ
  -- u steps move the edge by -2πσA and v steps by 2πσc, modulo 2π
  have key : ∀ δ : ℝ, (π * y) * δ < 0 → |δ| ≤ 2 * π * A → ∀ (x : ℝ) (l : ℤ), x = θ + δ + 2 * π * l → dpi x < dpi θ := by
    intro δ h4 h5 x l hx
    rw [ed, hx, eθ, show π + π * y + 2 * π * n + δ + 2 * π * l = π + π * y + 2 * π * ((n + l : ℤ) : ℝ) + δ by push_cast; ring]
    exact dpi_closer hs h4 (by nlinarith) _
  have a1 : |-(2 * π * A)| ≤ 2 * π * A := by rw [abs_neg, abs_of_pos h1]
  have a2 : |2 * π * A| ≤ 2 * π * A := by rw [abs_of_pos h1]
  have a3 : |-(2 * π * c)| ≤ 2 * π * A := by rw [abs_neg, abs_of_pos h2]; exact h3
  have a4 : |2 * π * c| ≤ 2 * π * A := by rw [abs_of_pos h2]; exact h3
  have b1 : 1 ≤ u ∧ u ≤ max u v := ⟨hu, le_max_left _ _⟩
  have b2 : 1 ≤ v ∧ v ≤ max u v := ⟨hv, le_max_right _ _⟩
  have hy0 : π * y ≠ 0 := fun h => by rw [h, abs_zero] at hθ; linarith
  rcases Plane.sg_cases α (i+1) with hσ | hσ <;> rw [hσ] at hm hk <;> rcases lt_or_gt_of_ne hy0 with h0 | h0
  · refine ⟨⟨v, b2.1, b2.2, key (2 * π * c) (by nlinarith) a4 _ k ?_⟩, u, b1.1, b1.2, key (2 * π * A) (by nlinarith) a2 _ (-m) ?_⟩
    · linear_combination (2 * π) * hk
    · push_cast; linear_combination (-2 * π) * hm
  · refine ⟨⟨u, b1.1, b1.2, key (-(2 * π * A)) (by nlinarith) a1 _ m ?_⟩, v, b2.1, b2.2,
      key (-(2 * π * c)) (by nlinarith) a3 _ (-k) ?_⟩
    · linear_combination (2 * π) * hm
    · push_cast; linear_combination (-2 * π) * hk
  · refine ⟨⟨u, b1.1, b1.2, key (2 * π * A) (by nlinarith) a2 _ m ?_⟩, v, b2.1, b2.2, key (2 * π * c) (by nlinarith) a4 _ (-k) ?_⟩
    · linear_combination (2 * π) * hm
    · push_cast; linear_combination (-2 * π) * hk
  · refine ⟨⟨v, b2.1, b2.2, key (-(2 * π * c)) (by nlinarith) a3 _ k ?_⟩, u, b1.1, b1.2,
      key (-(2 * π * A)) (by nlinarith) a1 _ (-m) ?_⟩
    · linear_combination (2 * π) * hk
    · push_cast; linear_combination (-2 * π) * hm

/-- An infinite table has only the types u_j. -/
theorem mem_top {i : Species} (hi : i.mem ⊤) : ∃ j : ℕ, 1 ≤ j ∧ i = .U j := by
  cases i with
  | U j => exact ⟨j, hi.1, rfl⟩
  | V j => exact absurd hi.2 (by simp)

/-- **Only finitely many types have their exit outside a neighbourhood of π** (13_matching.tex:92-93; by `line_step` the lines at
ϑ ± a differ only at an exit or an entrance): for irrational α and ε > 0 only finitely many types have an exit height at distance
at least ε from π. -/
theorem exits_finite (hL : IsLen α ⊤) {ε : ℝ} (hε : 0 < ε) : {i : Species | i.mem ⊤ ∧ ε ≤ dpi (exitH α i)}.Finite := by
  have hπ := Real.pi_pos
  obtain ⟨r, hr⟩ := exists_A_lt hL (show 0 < ε / π by positivity)
  rw [lt_div_iff₀ hπ] at hr
  refine ((Finset.range (r+1)).finite_toSet.image Species.U).subset ?_
  rintro i ⟨hi, h⟩
  obtain ⟨j, hj, rfl⟩ := mem_top hi
  refine ⟨j, ?_, rfl⟩
  rw [Finset.coe_range, mem_Iio]
  by_contra h1
  have hd := Species.data hL (.U j) (Species.idx_mem hi)
  have h2 : dpi (exitH α (.U j)) = π * (row α j).A := dpi_tie hd.wid_pos.le hd.wid_lt.le (Species.sg_cases (.U j))
  rw [h2] at h
  have h3 : (row α j).A ≤ (row α (r+1)).A := by
    rcases (show r + 1 ≤ j by omega).eq_or_lt with h4 | h4
    · rw [h4]
    · exact (hL.A_strict (by omega) h4 le_top).le
  nlinarith

/-! ### The differences of the line measures of μ -/

/-- Lines with the same transforms are equal. -/
theorem lineM_ext {m : Measure (Circ × ℝ)} [IsFiniteMeasure m] {θ θ' : Circ} (h : ∀ q : ℝ, q ≠ 0 → ML q m θ = ML q m θ') :
    lineM m θ = lineM m θ' := by
  refine Measure.ext_of_charFun
    (Continuous.ext_on (dense_compl_singleton (0:ℝ)) continuous_charFun continuous_charFun fun q hq => ?_)
  rw [charFun_lineM, charFun_lineM, h q hq]

/-- The line measures of a measure invariant under conjugation agree at the heights θ and -θ. -/
theorem line_neg [IsFiniteMeasure μ] (hμ : μ.map reflCyl = μ) (θ : Circ) : lineM (mC μ) (-θ) = lineM (mC μ) θ :=
  lineM_ext fun _ hq => ML_neg hμ hq θ

/-- **Where the comparison in (5.28) does not change the two lines agree** (13_matching.tex:76-77): if the offset s lies strictly
between πA_{r+1} and πA_r, the line measures at the heights π + s ∓ a are equal. -/
theorem line_flat [IsFiniteMeasure μ] (hL : IsLen α Λ) (hD : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α H μ r) {r : ℕ}
    (hΛ : ((r+1:ℕ):ℕ∞) ≤ Λ) {s : ℝ} (h1 : π * (row α (r+1)).A < s) (h2 : s < π * ((row α (r+1)).A + (row α (r+1)).c)) :
    lineM (mC μ) ((π + (s - π*α) : ℝ) : Circ) = lineM (mC μ) ((π + (s + π*α) : ℝ) : Circ) := by
  refine lineM_ext fun q hq => ?_
  have m1 := min_le_left (s - π * (row α (r+1)).A) (π * ((row α (r+1)).A + (row α (r+1)).c) - s)
  have m2 := min_le_right (s - π * (row α (r+1)).A) (π * ((row α (r+1)).A + (row α (r+1)).c) - s)
  have h := ML_kink (mC μ) hq (s₀ := s) (lt_min (sub_pos.2 h1) (sub_pos.2 h2)) (g := fun s => comb α (hh H q) q s (r+1)) (κ := 0)
    (comb_differentiable _ _ _ _ _) (fun t a b => off_SS hL hD hΛ (by linarith) (by linarith) hq)
    (fun t a b => by rw [off_SS hL hD hΛ (by linarith) (by linarith) hq]; ring)
  rw [neg_zero] at h
  exact sub_eq_zero.1 h

section Irr
variable (hL : IsLen α ⊤) (C : Plane.Competitor α ⊤ T ρ τ) (hD : ∀ r : ℕ, 1 ≤ r → DRow α (Plane.holes ⊤ T ρ τ) μ r)
  (hμ : μ.map reflCyl = μ)
include hL C hD hμ

theorem line_step_pos [IsFiniteMeasure μ] {s : ℝ} (h0 : 0 < s) (h1 : s ≤ π) :
    lineM (mC μ) (((π + s : ℝ) : Circ) - ((π*α : ℝ) : Circ)) + exitM α ⊤ ρ τ (-((π + s : ℝ) : Circ)) =
      lineM (mC μ) (((π + s : ℝ) : Circ) + ((π*α : ℝ) : Circ)) + exitM α ⊤ ρ τ ((π + s : ℝ) : Circ) := by
  have hπ := Real.pi_pos
  rcases h1.eq_or_lt with rfl | h1
  · -- the edge 0
    have e : ((π + π : ℝ) : Circ) = 0 := by
      rw [show (0:Circ) = ((0:ℝ) : Circ) from rfl]
      exact coe_eq 1 (by push_cast; ring)
    have h2 : exitM α ⊤ ρ τ 0 = 0 := exitM_zero ρ τ fun i hi => (exit_ne hL hi).1
    rw [e, neg_zero, h2, zero_sub, zero_add, line_neg hμ]
  by_cases h2 : ∃ r : ℕ, s = π * (row α (r+1)).A
  · -- the entrance or exit of the type r+1
    obtain ⟨r, rfl⟩ := h2
    obtain ⟨j1, j2⟩ := line_jump hL C (fun r h _ => hD r h) hμ (show 1 ≤ r+1 by omega) (ENat.natCast_lt_top _)
    obtain ⟨x1, x2⟩ := exitM_row hL ρ τ (show 1 ≤ r+1 by omega) (ENat.natCast_lt_top (r+1))
    have e0 : exitH α (.U (r+1)) = π * (1 - (row α (r+1)).σ * (row α (r+1)).A) := rfl
    rw [AddCircle.coe_sub, AddCircle.coe_add, ← e0] at j1 j2
    rw [AddCircle.coe_neg] at j2
    rcases Plane.sg_cases α (r+1) with hσ | hσ
    · have e : ((π + π * (row α (r+1)).A : ℝ) : Circ) = -((exitH α (.U (r+1)) : ℝ) : Circ) := by
        rw [← AddCircle.coe_neg, e0, hσ]
        exact coe_eq 1 (by push_cast; ring)
      rw [e, neg_neg, x1, x2, add_zero]
      exact j2.symm
    · have e : ((π + π * (row α (r+1)).A : ℝ) : Circ) = ((exitH α (.U (r+1)) : ℝ) : Circ) := by
        rw [e0, hσ]; congr 1; ring
      rw [e, x1, x2, add_zero]
      exact j1
  · -- no entrance and no exit
    push Not at h2
    obtain ⟨r, h3, h4⟩ := exists_row hL h0 h1 h2
    have h5 := line_flat hL (fun r h _ => hD r h) (le_top : ((r+1:ℕ):ℕ∞) ≤ ⊤) h3 h4
    have key : ∀ i : Species, i.mem ⊤ → ∀ ς : ℝ, ς = 1 ∨ ς = -1 → ((exitH α i : ℝ) : Circ) ≠ ((ς * (π + s) : ℝ) : Circ) := by
      intro i hi ς hς h
      obtain ⟨j, hj, rfl⟩ := mem_top hi
      have hd := Species.data hL (.U j) (Species.idx_mem hi)
      have a1 : 0 < (row α j).A := hd.wid_pos
      have a2 : (row α j).A < 1 := hd.wid_lt
      have b1 : 0 < π * (row α j).A := mul_pos hπ a1
      have b2 : π * (row α j).A < π := by nlinarith
      obtain ⟨n, hn⟩ := coe_iff.1 h
      have e0 : exitH α (.U j) = π * (1 - (row α j).σ * (row α j).A) := rfl
      rw [e0] at hn
      have hne := h2 (j-1)
      rw [show j - 1 + 1 = j by omega] at hne
      -- the integer is determined by the ranges
      have hn' : ∀ (x : ℝ) (k : ℤ), x = 2 * π * k → |x| < 2 * π → x = 0 := fun x k hx hx2 => by
        rw [hx, abs_mul, abs_of_pos (show (0:ℝ) < 2 * π by positivity)] at hx2
        have h6 : |(k:ℝ)| < 1 := by
          by_contra h7
          nlinarith
        have h8 : |k| < 1 := by exact_mod_cast h6
        rw [hx, Int.abs_lt_one_iff.1 h8, Int.cast_zero, mul_zero]
      rcases hς with rfl | rfl <;> rcases Plane.sg_cases α j with hσ | hσ <;> rw [hσ] at hn
      · have := hn' (-(π * (row α j).A) - s) n (by linear_combination hn) (by rw [abs_lt]; constructor <;> linarith)
        linarith
      · have := hn' (π * (row α j).A - s) n (by linear_combination hn) (by rw [abs_lt]; constructor <;> linarith)
        exact hne (by linarith)
      · have := hn' (s - π * (row α j).A) (n-1) (by push_cast; linear_combination hn) (by rw [abs_lt]; constructor <;> linarith)
        exact hne (by linarith)
      · have := hn' (s + π * (row α j).A) (n-1) (by push_cast; linear_combination hn) (by rw [abs_lt]; constructor <;> linarith)
        linarith
    have x1 : exitM α ⊤ ρ τ ((π + s : ℝ) : Circ) = 0 := exitM_zero ρ τ fun i hi h =>
      key i hi 1 (Or.inl rfl) (by rw [one_mul]; exact h)
    have x2 : exitM α ⊤ ρ τ (-((π + s : ℝ) : Circ)) = 0 := exitM_zero ρ τ fun i hi h =>
      key i hi (-1) (Or.inr rfl) (by rw [neg_one_mul, AddCircle.coe_neg]; exact h)
    rw [x1, x2, add_zero, add_zero, ← AddCircle.coe_sub, ← AddCircle.coe_add, add_sub_assoc, add_assoc]
    exact h5

/-- **The differences of the line measures** (13_matching.tex:32-39,72-77,95-97): let α be irrational and let μ be a finite
measure, invariant under conjugation, whose potential satisfies (5.3) in all rows (`DRow`).  Then at every edge ϑ ≠ π,
μ_{ϑ-a} + Σ_{-t_j=ϑ} ρ_j dx = μ_{ϑ+a} + Σ_{t_j=ϑ} ρ_j dx, as for the strings. -/
theorem line_step [IsFiniteMeasure μ] {ϑ : Circ} (hϑ : ϑ ≠ ((π : ℝ) : Circ)) :
    lineM (mC μ) (ϑ - ((π*α : ℝ) : Circ)) + exitM α ⊤ ρ τ (-ϑ) = lineM (mC μ) (ϑ + ((π*α : ℝ) : Circ)) + exitM α ⊤ ρ τ ϑ := by
  have hπ := Real.pi_pos
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective ϑ
  change (t : Circ) ≠ _ at hϑ
  change lineM (mC μ) ((t : Circ) - _) + exitM α ⊤ ρ τ (-(t : Circ)) = lineM (mC μ) ((t : Circ) + _) + exitM α ⊤ ρ τ (t : Circ)
  obtain ⟨y, n, hy, e⟩ := exists_rep (t - π)
  have e1 : (t : Circ) = ((π + π * y : ℝ) : Circ) := coe_eq n (by linear_combination e)
  have hs : |π * y| ≤ π := by rw [abs_mul, abs_of_pos hπ]; nlinarith
  rw [abs_le] at hs
  rcases lt_trichotomy (π * y) 0 with h | h | h
  · -- the reflected edge
    have h1 := line_step_pos hL C hD hμ (s := -(π * y)) (by linarith) (by linarith [hs.1])
    have e2 : ((π + -(π * y) : ℝ) : Circ) = -(t : Circ) := by
      rw [e1, ← AddCircle.coe_neg]; exact coe_eq 1 (by push_cast; ring)
    rw [e2, neg_neg, show -(t : Circ) - ((π*α : ℝ) : Circ) = -((t : Circ) + ((π*α : ℝ) : Circ)) by abel,
      show -(t : Circ) + ((π*α : ℝ) : Circ) = -((t : Circ) - ((π*α : ℝ) : Circ)) by abel, line_neg hμ, line_neg hμ] at h1
    exact h1.symm
  · exact absurd (by rw [e1, h, add_zero]) hϑ
  · rw [e1]
    exact line_step_pos hL C hD hμ h hs.2

end Irr

/-! ### The signed measures Δ_θ -/

/-- Δ_θ = μ_θ - μ_θ', the difference of the restrictions of two finite measures to the height θ, a signed measure on the line. -/
def lineD (m m' : Measure (Circ × ℝ)) [IsFiniteMeasure m] [IsFiniteMeasure m'] (θ : Circ) : SignedMeasure ℝ :=
  (lineM m θ).toSignedMeasure - (lineM m' θ).toSignedMeasure

theorem lineD_zero {m m' : Measure (Circ × ℝ)} [IsFiniteMeasure m] [IsFiniteMeasure m'] {θ : Circ} (h : lineD m m' θ = 0) :
    lineM m θ = lineM m' θ :=
  Measure.toSignedMeasure_eq_toSignedMeasure_iff.1 (sub_eq_zero.1 h)

theorem lineM_univ (m : Measure (Circ × ℝ)) (θ : Circ) : lineM m θ univ = m {p | p.1 = θ} := by
  unfold lineM
  rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]

/-- The masses of different lines add up to at most the total mass. -/
theorem lines_le (m : Measure (Circ × ℝ)) {ι : Type*} [Countable ι] {θ : ι → Circ} (hθ : Function.Injective θ) :
    ∑' k, lineM m (θ k) univ ≤ m univ := by
  have hS : ∀ k, MeasurableSet {p : Circ × ℝ | p.1 = θ k} := fun k => measurable_fst (measurableSet_singleton _)
  simp only [lineM_univ]
  refine tsum_measure_le_measure_univ (fun k => (hS k).nullMeasurableSet) fun k k' hk => ?_
  exact (disjoint_left.2 fun p hp hp' => hk (hθ ((show p.1 = θ k from hp).symm.trans hp'))).aedisjoint

/-- **The total variations on an orbit** (13_matching.tex:97-101): Σ_k ‖Δ_{θ_k}‖_TV is at most the sum of the two masses, for
distinct heights θ_k. -/
theorem lineD_sum (m m' : Measure (Circ × ℝ)) [IsFiniteMeasure m] [IsFiniteMeasure m'] {ι : Type*} [Countable ι] {θ : ι → Circ}
    (hθ : Function.Injective θ) : ∑' k, (lineD m m' (θ k)).totalVariation univ ≤ m univ + m' univ := by
  have h1 : ∑' k, (lineD m m' (θ k)).totalVariation univ ≤ ∑' k, (lineM m (θ k) univ + lineM m' (θ k) univ) := by
    refine tsum_le_tsum fun k => ?_
    beta_reduce
    rw [SignedMeasure.totalVariation_eq_variation]
    have h := VectorMeasure.variation_sub_le (μ := (lineM m (θ k)).toSignedMeasure) (ν := (lineM m' (θ k)).toSignedMeasure) univ
    rw [Measure.variation_toSignedMeasure, Measure.variation_toSignedMeasure] at h
    exact h
  rw [tsum_add] at h1
  exact h1.trans (add_le_add (lines_le m hθ) (lines_le m' hθ))
theorem exitM_fin (hL : IsLen α Λ) (C : Plane.Competitor α Λ T ρ τ) (ϑ : Circ) : IsFiniteMeasure (exitM α Λ ρ τ ϑ) := by
  by_cases h : ∃ i : Species, i.mem Λ ∧ ((exitH α i : ℝ) : Circ) = ϑ
  · obtain ⟨i, hi, rfl⟩ := h
    rw [exitM_self hL ρ τ hi]
    have h1 : Integrable (spd ρ τ i) := by
      cases i with
      | U j => exact C.int_ρ j hi.1 hi.2
      | V j => exact C.int_τ j hi.2
    exact isFiniteMeasure_withDensity_ofReal h1.2
  · push Not at h
    rw [exitM_zero ρ τ h]
    infer_instance

/-- The points θ + 2ka, k ∈ ℤ, of an orbit are distinct for irrational α. -/
theorem orbit_inj (hL : IsLen α ⊤) (θ : Circ) : Function.Injective fun k : ℤ => θ + ((k * (2 * (π*α)) : ℝ) : Circ) := by
  intro k l h
  have h1 : (((k * (2 * (π*α)) : ℝ) : Circ)) = ((l * (2 * (π*α)) : ℝ) : Circ) := add_left_cancel h
  obtain ⟨n, hn⟩ := coe_iff.1 h1
  by_contra hkl
  refine sin_ne hL (sub_ne_zero.2 hkl) ?_
  rw [show (((k - l : ℤ) : ℝ)) * (π*α) = n * π by push_cast; linear_combination hn / 2]
  exact Real.sin_int_mul_pi n

section Irr
variable (hL : IsLen α ⊤) (C : Plane.Competitor α ⊤ T ρ τ) (hD : ∀ r : ℕ, 1 ≤ r → DRow α (Plane.holes ⊤ T ρ τ) μ r)
  (hμ : μ.map reflCyl = μ)
include hL C

/-- On every orbit Σ_k ‖Δ_{θ_k}‖_TV ≤ ν + Σ_j u_j ∫ρ_j, where ν is the mass of μ. -/
theorem delta_sum [IsFiniteMeasure μ] [IsFiniteMeasure (strS α ρ τ)] (θ : Circ) :
    ∑' k : ℤ, (lineD (mC μ) (strS α ρ τ) (θ + ((k * (2 * (π*α)) : ℝ) : Circ))).totalVariation univ ≤
      μ univ + ENNReal.ofReal (nuS α ⊤ ρ τ) := by
  refine (lineD_sum _ _ (orbit_inj hL θ)).trans (add_le_add ?_ (le_of_eq ?_))
  · unfold mC
    rw [inl_emb.comap_apply]
    exact measure_mono (subset_univ _)
  · haveI := target_fin hL C
    have h := target_real hL C
    rw [← h, ofReal_measureReal]
    unfold strS
    rw [Measure.map_apply measurable_swap MeasurableSet.univ, preimage_univ]

include hD hμ

/-- **Δ_{ϑ-a} = Δ_{ϑ+a} at every edge ϑ ≠ π** (13_matching.tex:95-97), under the premises of `line_step`. -/
theorem delta_step [IsFiniteMeasure μ] [IsFiniteMeasure (strS α ρ τ)] {ϑ : Circ} (hϑ : ϑ ≠ ((π : ℝ) : Circ)) :
    lineD (mC μ) (strS α ρ τ) (ϑ - ((π*α : ℝ) : Circ)) = lineD (mC μ) (strS α ρ τ) (ϑ + ((π*α : ℝ) : Circ)) := by
  haveI f1 := exitM_fin hL C ϑ
  haveI f2 := exitM_fin hL C (-ϑ)
  have h1 := line_step hL C hD hμ hϑ
  have h2 : lineM (strS α ρ τ) (ϑ - ((π*α : ℝ) : Circ)) + exitM α ⊤ ρ τ (-ϑ) =
      lineM (strS α ρ τ) (ϑ + ((π*α : ℝ) : Circ)) + exitM α ⊤ ρ τ ϑ := str_step α ⊤ ρ τ ϑ
  have h3 := Measure.toSignedMeasure_congr h1
  have h4 := Measure.toSignedMeasure_congr h2
  rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add] at h3 h4
  have h5 := sub_eq_sub_iff_add_eq_add.2 (h3.trans (add_comm _ _))
  have h6 := sub_eq_sub_iff_add_eq_add.2 (h4.trans (add_comm _ _))
  unfold lineD
  rw [sub_eq_sub_iff_add_eq_add]
  exact (sub_eq_sub_iff_add_eq_add.1 (h5.trans h6.symm)).trans (add_comm _ _)

/-- **The line measures at irrational angles** (13_matching.tex:89-102): if μ is invariant under conjugation and its potential
satisfies (5.3) in all rows, the restriction of μ to every height θ is Σ_{θ_{j,r}=θ} ρ_j dx.  Between the edge π and infinity Δ_θ
does not change along the orbit of θ, and the sum of the total variations is finite. -/
theorem lines_agree [IsFiniteMeasure μ] (θ : Circ) : lineM (mC μ) θ = lineM (strS α ρ τ) θ := by
  haveI := strS_fin hL C
  refine lineD_zero ?_
  obtain ⟨D, hD0⟩ : ∃ D : ℤ → SignedMeasure ℝ, D = fun k : ℤ =>
    lineD (mC μ) (strS α ρ τ) (θ + ((k * (2 * (π*α)) : ℝ) : Circ)) := ⟨_, rfl⟩
  have z : D 0 = lineD (mC μ) (strS α ρ τ) θ := by rw [hD0]; simp
  have step : ∀ k : ℤ, θ + (((2 * k + 1) * (π*α) : ℝ) : Circ) ≠ ((π : ℝ) : Circ) → D k = D (k+1) := fun k hk => by
    have h := delta_step hL C hD hμ hk
    rw [add_sub_assoc, add_assoc, ← AddCircle.coe_sub, ← AddCircle.coe_add] at h
    rw [hD0]
    beta_reduce
    rw [show ((k:ℝ) * (2 * (π*α))) = (2 * k + 1) * (π*α) - π*α by ring,
      show (((k + 1 : ℤ) : ℝ) * (2 * (π*α))) = (2 * k + 1) * (π*α) + π*α by push_cast; ring]
    exact h
  -- one of the two tails does not meet the edge π
  have tail : ∃ f : ℕ → ℤ, Function.Injective f ∧ ∀ n : ℕ, D (f n) = D 0 := by
    by_cases h : ∃ n₀ : ℕ, θ + (((2 * ((n₀ : ℤ) : ℝ) + 1) * (π*α) : ℝ) : Circ) = ((π : ℝ) : Circ)
    · obtain ⟨n₀, h0⟩ := h
      refine ⟨fun n => -(n:ℤ), fun a b hab => by simpa using hab, fun n => ?_⟩
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← ih]
        have h1 := step (-((n+1 : ℕ) : ℤ)) fun h2 => by
          have h3 := orbit_inj hL θ (a₁ := (n : ℤ) + n₀ + 1) (a₂ := 0) (by
            beta_reduce
            have h4 := h2.trans h0.symm
            have h5 := add_left_cancel h4
            obtain ⟨l, hl⟩ := coe_iff.1 h5
            congr 1
            refine coe_eq (-l) ?_
            push_cast at hl ⊢
            linear_combination -hl)
          omega
        rw [h1]
        congr 1
        push_cast; ring
    · push Not at h
      refine ⟨fun n => (n:ℤ), fun a b hab => by simpa using hab, fun n => ?_⟩
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← ih, step n (h n)]
        push_cast; rfl
  obtain ⟨f, hf, ht⟩ := tail
  have h1 : ∑' n : ℕ, (D (f n)).totalVariation univ ≤ ∑' k : ℤ, (D k).totalVariation univ :=
    tsum_comp_le_tsum_of_injective hf fun k : ℤ => (D k).totalVariation univ
  have h2 : ∑' k : ℤ, (D k).totalVariation univ < ⊤ := by
    rw [hD0]
    exact (delta_sum hL C θ).trans_lt (ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, ENNReal.ofReal_lt_top⟩)
  have h3 : (D 0).totalVariation univ = 0 := by
    by_contra h4
    have h5 := h1.trans_lt h2
    simp only [ht] at h5
    rw [ENNReal.tsum_const_eq_top_of_ne_zero h4] at h5
    exact lt_irrefl _ h5
  rw [← z]
  exact VectorMeasure.ext fun s _ => SignedMeasure.null_of_totalVariation_zero _ (measure_mono_null (subset_univ s) h3)

end Irr

/-- **Positivity leaves no other mass** (13_matching.tex:103-105): a finite measure on the cylinder with its two ends that agrees
on the lines of a countable set F of heights with a measure m' carried by F × ℝ, and whose mass is at most that of m', is m'. -/
theorem eq_of_lines [IsFiniteMeasure μ] {m' : Measure (Circ × ℝ)} [IsFiniteMeasure m'] {F : Set Circ} (hF : F.Countable)
    (h0 : m' (F ×ˢ univ)ᶜ = 0) (h : ∀ θ ∈ F, lineM (mC μ) θ = lineM m' θ) (hm : μ.real univ ≤ m'.real univ) :
    μ = m'.map Sum.inl := by
  have hS : MeasurableSet (F ×ˢ (univ : Set ℝ)) := hF.measurableSet.prod MeasurableSet.univ
  have h1 : ∀ θ ∈ F, ∀ q : ℝ, q ≠ 0 → ML q (mC μ) θ = ML q m' θ := fun θ hθ q _ => by
    rw [← charFun_lineM, ← charFun_lineM, h θ hθ]
  have h2 : m' ≤ mC μ := by
    refine Measure.le_intro fun E hE _ => ?_
    have h3 := measure_inter_add_sdiff (μ := m') E hS
    have h4 : m' (E \ (F ×ˢ univ)) = 0 := measure_mono_null (fun p hp => hp.2) h0
    rw [h4, add_zero] at h3
    rw [← h3, ← agree_lines hF h1 (hE.inter hS) inter_subset_right]
    exact measure_mono inter_subset_left
  have h3 : m'.real univ ≤ (mC μ).real univ := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (h2 univ)
  have h4 := cyl_mass (μ := μ)
  have p1 := measureReal_nonneg (μ := μ) (s := {Sum.inr true})
  have p2 := measureReal_nonneg (μ := μ) (s := {Sum.inr false})
  have e1 : μ {Sum.inr true} = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (by linarith)
  have e2 : μ {Sum.inr false} = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (by linarith)
  have e3 : m' = mC μ := by
    refine Measure.eq_of_le_of_measure_univ_eq h2 ?_
    refine (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
    linarith
  conv_lhs => rw [cyl_split μ, e1, e2, zero_smul, zero_smul, add_zero, add_zero, ← e3]

/-- **(1.6) at irrational angles from the line measures** (13_matching.tex:89-105): if a finite measure μ on the cylinder is
invariant under conjugation, its potential satisfies (5.3) in all rows (`DRow`) and its mass is at most Σ_j u_j ∫ρ_j, then μ is
the string measure, without mass at the ends. -/
theorem strings_by_lines [IsFiniteMeasure μ] (hL : IsLen α ⊤) (C : Plane.Competitor α ⊤ T ρ τ)
    (hD : ∀ r : ℕ, 1 ≤ r → DRow α (Plane.holes ⊤ T ρ τ) μ r) (hμ : μ.map reflCyl = μ) (hm : μ.real univ ≤ nuS α ⊤ ρ τ) :
    μ = (Plane.target α ⊤ ρ τ).map fun p => (Sum.inl (p.2, p.1) : Cyl) := by
  haveI := strS_fin hL C
  have hν : (strS α ρ τ).real univ = nuS α ⊤ ρ τ := by
    unfold strS
    rw [measureReal_def, Measure.map_apply measurable_swap MeasurableSet.univ, preimage_univ]
    exact target_real hL C
  rw [eq_of_lines (countable_phases α) (strS_phases α ρ τ) (fun θ _ => lines_agree hL C hD hμ θ) (hm.trans hν.ge)]
  unfold strS
  rw [Measure.map_map measurable_inl measurable_swap]
  rfl

#print axioms closer_bounded
#print axioms exits_finite
#print axioms line_flat
#print axioms line_step
#print axioms delta_step
#print axioms delta_sum
#print axioms lines_agree
#print axioms strings_by_lines
end XXZ.AnnalsGibbs.TBA.Ang
end
