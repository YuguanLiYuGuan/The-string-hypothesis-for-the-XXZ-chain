import AnnalsGibbs.ClaudeTBAGapC23
import AnnalsGibbs.ClaudeTBAArith

/-!
The last two exits and the two orbits of the grid at rational angles (13_matching.tex:79-87).

α = p/s in lowest terms, with the table of J rows, s = u_J + v_J, a = πα, and t_J = `exitH α (.U J)` = π(1 - σ_J/s).
Here 0 < α ≤ 1/2; the lists for 1/2 < α < 1 are those of 1-α (01_statement.tex:103-106).

* `exit_closest`: the distance of ±t_J to π modulo 2π is π/s; both lie on one orbit of the translation by 2a, every height of this
  orbit has at least this distance, and only ±t_J attain it.
* `orb`: the orbit of a height under the translation by 2a, modulo 2π.
* `grid_orbits`: πℤ/s modulo 2π is the disjoint union of the orbits of t_J - a and of π - a, with s points each; the first
  contains the four heights ±t_J ± a of (5.30) and of its reflection, the second contains π + a.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Original
open Lim Seg Plane Ang

variable {α : ℝ} {J : ℕ}

/-- The distance to π modulo 2π is attained. -/
theorem dpi_attained (x : ℝ) : ∃ n : ℤ, dpi x = |x - π - 2 * π * n| := by
  have hπ := Real.pi_pos
  obtain ⟨y, n, hy, hx⟩ := exists_rep x
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  rcases le_total 0 y with h | h
  · refine ⟨n, ?_⟩
    have e : x = π * (1 - 1 * (1 - y)) + 2 * π * n := by rw [hx]; ring
    have e' : x - π - 2 * π * n = -(π * (1 - y)) := by rw [hx]; ring
    rw [e', abs_neg, abs_of_nonneg (mul_nonneg hπ.le (by linarith)), e, dpi_shift,
      dpi_tie (by linarith) (by linarith) (Or.inl rfl)]
  · refine ⟨n - 1, ?_⟩
    have e : x = π * (1 - (-1) * (1 + y)) + 2 * π * ((n - 1 : ℤ) : ℝ) := by rw [hx]; push_cast; ring
    have e' : x - π - 2 * π * ((n - 1 : ℤ) : ℝ) = π * (1 + y) := by rw [hx]; push_cast; ring
    rw [e', abs_of_nonneg (mul_nonneg hπ.le (by linarith)), e, dpi_shift,
      dpi_tie (by linarith) (by linarith) (Or.inr rfl)]

/-- The table at α = p/s: t_J = π(1 - e/s) with e = σ_J = ±1. -/
theorem exit_last (hJ : Complete α J) : ∃ p e : ℤ, (e = 1 ∨ e = -1) ∧ (e : ℝ) = (row α J).σ ∧
    α = p / ((row α J).u + (row α J).v : ℕ) ∧
    exitH α (.U J) = π * (1 - e / ((row α J).u + (row α J).v : ℕ)) := by
  obtain ⟨hc, p, hp, -, -⟩ := hJ.rational
  have hA : (row α J).A = 1 / ((row α J).u + (row α J).v : ℕ) := by rw [← hJ.c_eq, hc]
  have h1 : exitH α (.U J) = π * (1 - (row α J).σ * (row α J).A) := rfl
  rcases Ang.sg_cases α J with h | h
  · exact ⟨p, 1, Or.inl rfl, by rw [h]; norm_num, hp, by rw [h1, h, hA]; push_cast; ring⟩
  · exact ⟨p, -1, Or.inr rfl, by rw [h]; norm_num, hp, by rw [h1, h, hA]; push_cast; ring⟩

/-- The arc of the strings of type U_J leads from -t_J to t_J in steps of 2a. -/
theorem exit_reflect (α : ℝ) (J : ℕ) :
    ∃ k : ℤ, ((-exitH α (.U J) : ℝ) : Circ) = ((exitH α (.U J) + k * (2 * (π*α)) : ℝ) : Circ) := by
  obtain ⟨m, hm⟩ := spec_edge α (.U J)
  refine ⟨-((Species.U J).len α : ℤ), coe_eq (-m) ?_⟩
  unfold exitH
  push_cast
  linear_combination hm

/-- **The two last exits are the closest edges to π of their orbit** (13_matching.tex:79-83), s = u_J + v_J. -/
theorem exit_closest (hJ : Complete α J) :
    dpi (exitH α (.U J)) = π / ((row α J).u + (row α J).v : ℕ) ∧
    (∃ k : ℤ, ((-exitH α (.U J) : ℝ) : Circ) = ((exitH α (.U J) + k * (2 * (π*α)) : ℝ) : Circ)) ∧
    ∀ k : ℤ, π / ((row α J).u + (row α J).v : ℕ) ≤ dpi (exitH α (.U J) + k * (2 * (π*α))) ∧
      (dpi (exitH α (.U J) + k * (2 * (π*α))) = π / ((row α J).u + (row α J).v : ℕ) →
        ((exitH α (.U J) + k * (2 * (π*α)) : ℝ) : Circ) = ((exitH α (.U J) : ℝ) : Circ) ∨
        ((exitH α (.U J) + k * (2 * (π*α)) : ℝ) : Circ) = ((-exitH α (.U J) : ℝ) : Circ)) := by
  have hπ := Real.pi_pos
  obtain ⟨p, e, he, -, hp, ht⟩ := exit_last hJ
  have hs1 := period_pos hJ
  set s := (row α J).u + (row α J).v with hs
  have hs2 : (1:ℝ) ≤ s := by exact_mod_cast hs1
  have hs0 : (s:ℝ) ≠ 0 := by positivity
  have he' : (e:ℝ) = 1 ∨ (e:ℝ) = -1 := by exact_mod_cast he
  refine ⟨?_, exit_reflect α J, fun k => ?_⟩
  · rw [ht, show (1:ℝ) - e / s = 1 - e * (1 / s) by ring,
      dpi_tie (by positivity) ((div_le_one (by positivity)).2 hs2) he']
    ring
  obtain ⟨n, hn⟩ := dpi_attained (exitH α (.U J) + k * (2 * (π*α)))
  have key : exitH α (.U J) + k * (2 * (π*α)) - π - 2 * π * n = π / s * ((2*k*p - e - 2*n*s : ℤ) : ℝ) := by
    rw [ht, hp]; push_cast; field_simp; ring
  have h0 : dpi (exitH α (.U J) + k * (2 * (π*α))) = π / s * |((2*k*p - e - 2*n*s : ℤ) : ℝ)| := by
    rw [hn, key, abs_mul, abs_of_pos (by positivity)]
  have hodd : (2*k*p - e - 2*n*s : ℤ) ≠ 0 := by
    intro h
    have : 2 * (k*p - n*s) = e := by linear_combination h
    omega
  have h1 : (1:ℝ) ≤ |((2*k*p - e - 2*n*s : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hodd
  have hq : 0 < π / s := by positivity
  refine ⟨by rw [h0]; nlinarith, fun h => ?_⟩
  have h2 : |((2*k*p - e - 2*n*s : ℤ) : ℝ)| = 1 := by
    rw [h0] at h
    exact mul_left_cancel₀ hq.ne' (by rw [h, mul_one])
  have h3 : ((2*k*p - e - 2*n*s : ℤ) : ℝ) = -e ∨ ((2*k*p - e - 2*n*s : ℤ) : ℝ) = e := by
    rcases (abs_eq zero_le_one).1 h2 with h | h <;> rcases he' with h' | h' <;> rw [h, h'] <;> simp
  rcases h3 with h3 | h3 <;> rw [h3] at key
  · refine Or.inl (coe_eq n ?_)
    have : exitH α (.U J) - π = π / s * (-e) := by rw [ht]; ring
    linear_combination key - this
  · refine Or.inr (coe_eq (n+1) ?_)
    have : exitH α (.U J) - π = -(π / s * e) := by rw [ht]; ring
    push_cast
    linear_combination key + this

/-- The orbit of the height θ under the translation by 2a. -/
def orb (α θ : ℝ) : Set Circ := range fun k : ℤ => ((θ + k * (2 * (π*α)) : ℝ) : Circ)

theorem mem_orb {θ x : ℝ} (k : ℤ) (h : ((x : ℝ) : Circ) = ((θ + k * (2 * (π*α)) : ℝ) : Circ)) : (x : Circ) ∈ orb α θ :=
  ⟨k, h.symm⟩

theorem orb_congr {θ θ' : ℝ} (h : ((θ' : ℝ) : Circ) ∈ orb α θ) : orb α θ' = orb α θ := by
  obtain ⟨k, hk⟩ := h
  have h1 : ∀ l : ℤ, ((θ' + l * (2 * (π*α)) : ℝ) : Circ) = ((θ + ((k + l : ℤ) : ℝ) * (2 * (π*α)) : ℝ) : Circ) := fun l => by
    rw [AddCircle.coe_add, ← hk, ← AddCircle.coe_add]
    congr 1; push_cast; ring
  ext x
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨k + l, (h1 l).symm⟩
  · rintro ⟨l, rfl⟩
    exact ⟨l - k, by simp only [h1]; rw [add_sub_cancel]⟩

/-- Every orbit has s = u_J + v_J points. -/
theorem orb_ncard (hJ : Complete α J) (θ : ℝ) : (orb α θ).ncard = (row α J).u + (row α J).v := by
  have hs1 := period_pos hJ
  have hp := orbit_period hJ (θ : Circ)
  set s := (row α J).u + (row α J).v with hs
  have h1 : orb α θ = (fun k : ℕ => ((θ + ((k:ℤ):ℝ) * (2 * (π*α)) : ℝ) : Circ)) '' (Finset.range s : Set ℕ) := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      have hs2 : (s:ℤ) ≠ 0 := by omega
      have h2 := Int.emod_nonneg k hs2
      have h3 := Int.emod_lt_of_pos k (by omega : (0:ℤ) < s)
      refine ⟨(k % s).toNat, by simp only [Finset.coe_range, mem_Iio]; omega, ?_⟩
      simp only [Int.toNat_of_nonneg h2]
      rw [AddCircle.coe_add, AddCircle.coe_add]
      exact (hp _ _).2 ⟨-(k / s), by linear_combination (Int.emod_add_mul_ediv k s)⟩
    · rintro ⟨k, -, rfl⟩
      exact ⟨k, rfl⟩
  rw [h1, Set.InjOn.ncard_image, Set.ncard_coe_finset, Finset.card_range]
  intro k hk l hl h
  simp only [Finset.coe_range, mem_Iio] at hk hl
  simp only at h
  obtain ⟨n, hn⟩ := (hp _ _).1 h
  have h4 : n = 0 := by
    by_contra h0
    rcases lt_or_gt_of_ne h0 with h5 | h5 <;> nlinarith
  rw [h4] at hn
  omega

/-- **The two orbits of the grid** (13_matching.tex:79-85): with s = u_J + v_J the set πℤ/s modulo 2π is the disjoint union of the
orbits of t_J - a and π - a under the translation by 2a, with s points each; ±t_J ± a are on the first one, π ± a on the
second. -/
theorem grid_orbits (hJ : Complete α J) :
    (range fun n : ℤ => ((π * n / ((row α J).u + (row α J).v : ℕ) : ℝ) : Circ)) =
      orb α (exitH α (.U J) - π*α) ∪ orb α (π - π*α) ∧
    Disjoint (orb α (exitH α (.U J) - π*α)) (orb α (π - π*α)) ∧
    (orb α (exitH α (.U J) - π*α)).ncard = (row α J).u + (row α J).v ∧ (orb α (π - π*α)).ncard = (row α J).u + (row α J).v ∧
    (∀ ς : ℝ, ς = 1 ∨ ς = -1 → ((ς * exitH α (.U J) - π*α : ℝ) : Circ) ∈ orb α (exitH α (.U J) - π*α) ∧
      ((ς * exitH α (.U J) + π*α : ℝ) : Circ) ∈ orb α (exitH α (.U J) - π*α)) ∧
    ((π + π*α : ℝ) : Circ) ∈ orb α (π - π*α) := by
  have hπ := Real.pi_pos
  obtain ⟨m, hm⟩ := exit_reflect α J
  have hsig : ∀ ς : ℝ, ς = 1 ∨ ς = -1 → ∃ k : ℤ, ((ς * exitH α (.U J) : ℝ) : Circ) =
      ((exitH α (.U J) + k * (2 * (π*α)) : ℝ) : Circ) := by
    rintro ς (rfl | rfl)
    · exact ⟨0, by congr 1; push_cast; ring⟩
    · exact ⟨m, by rw [neg_one_mul]; exact hm⟩
  have hs3 : ∀ ς : ℝ, ς = 1 ∨ ς = -1 → ((ς * exitH α (.U J) - π*α : ℝ) : Circ) ∈ orb α (exitH α (.U J) - π*α) ∧
      ((ς * exitH α (.U J) + π*α : ℝ) : Circ) ∈ orb α (exitH α (.U J) - π*α) := by
    intro ς hς
    obtain ⟨k, hk⟩ := hsig ς hς
    constructor
    · refine mem_orb k ?_
      rw [AddCircle.coe_sub, hk, ← AddCircle.coe_sub]
      congr 1; ring
    · refine mem_orb (k+1) ?_
      rw [AddCircle.coe_add, hk, ← AddCircle.coe_add]
      congr 1; push_cast; ring
  obtain ⟨hc, -⟩ := hJ.rational
  obtain ⟨p, e, he, -, hp, ht⟩ := exit_last hJ
  have h2 : orb α (π + (π * (row α J).c + π*α)) = orb α (exitH α (.U J) - π*α) := by
    refine orb_congr ?_
    have he' : (-e : ℝ) = 1 ∨ (-e : ℝ) = -1 := by
      rcases he with rfl | rfl <;> simp
    have h3 := (hs3 (-e) he').2
    have h4 : ((π + (π * (row α J).c + π*α) : ℝ) : Circ) = ((-(e:ℝ) * exitH α (.U J) + π*α : ℝ) : Circ) := by
      rcases he with h | h
      · refine coe_eq 1 ?_
        rw [ht, hc, h]; push_cast; ring
      · refine coe_eq 0 ?_
        rw [ht, hc, h]; push_cast; ring
    rw [h4]; exact h3
  refine ⟨?_, ?_, orb_ncard hJ _, orb_ncard hJ _, hs3, mem_orb 1 (by congr 1; push_cast; ring)⟩
  · have hs1 := period_pos hJ
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      obtain ⟨k, hk | hk⟩ := grid_cover hJ n
      · exact Or.inr (mem_orb k (by rw [hk, ← AddCircle.coe_add]))
      · rw [← h2]
        exact Or.inl (mem_orb k (by rw [hk, ← AddCircle.coe_add]))
    · set s := (row α J).u + (row α J).v with hs
      have hs0 : (s:ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
      rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · refine ⟨s - e - p + 2*k*p, ?_⟩
        simp only
        congr 1
        rw [ht, hp]; push_cast; field_simp
      · refine ⟨s - p + 2*k*p, ?_⟩
        simp only
        congr 1
        rw [hp]; push_cast; field_simp
  · rw [← h2, Set.disjoint_left]
    rintro x ⟨l, rfl⟩ ⟨k, hk⟩
    refine orbits_disjoint hJ k l ?_
    rw [← AddCircle.coe_add, ← AddCircle.coe_add]
    exact hk

#print axioms exit_closest
#print axioms grid_orbits

end XXZ.AnnalsGibbs.TBA.Original
