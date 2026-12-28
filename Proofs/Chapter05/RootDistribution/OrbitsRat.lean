import Original56.Orbits
import AnnalsGibbs.ClaudeTBAGapC23

/-!
Determination of the line measures at rational angles α = p/s on the grid πℤ/s (13_matching.tex:79-87).

m satisfies `Jumps` in the rows r ≤ J and `LineEnds`: (5.29) below the terminal pair, (5.30) at t_J, m_{π-a} = 0, a = πα.
Here 0 < α ≤ 1/2; the lists for 1/2 < α < 1 are those of 1-α (01_statement.tex:103-106).

* `exists_row_fin`: an offset in (πA_J, π) other than the πA_r lies between two neighbouring widths.
* `step_rat`: at every edge ϑ of the grid m_{ϑ-a} + Σ_{-t_j=ϑ} ρ_j dx = m_{ϑ+a} + Σ_{t_j=ϑ} ρ_j dx.
* `diff_step_rat`, `diff_orbit`: Δ_{ϑ-a} = Δ_{ϑ+a}, so Δ_θ = m_θ - m_θ^str is constant on both orbits of the grid under θ ↦ θ+2a.
* `base_line`: the value at π + π/s + a, a point of the first orbit, given by (5.30) and reflection.
* `lines_rat`: m_θ = m_θ^str at all heights of the grid.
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

variable {α : ℝ} {J : ℕ} {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ} {m : Measure (Circ × ℝ)}

/-! ### The differences on the grid -/

/-- Every offset in (πA_J,π) other than the πA_r, r ≤ J, lies in one of the intervals (πA_r, π(A_r+c_r)). -/
theorem exists_row_fin (hJ : Complete α J) {s : ℝ} (h0 : π * (row α J).A < s) (h1 : s < π)
    (hs : ∀ r : ℕ, 1 ≤ r → r ≤ J → s ≠ π * (row α r).A) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ J ∧ π * (row α r).A < s ∧ s < π * ((row α r).A + (row α r).c) := by
  classical
  have h2 : ∃ r : ℕ, 1 ≤ r ∧ π * (row α r).A < s := ⟨J, hJ.one_le, h0⟩
  obtain ⟨h3, h4⟩ := Nat.find_spec h2
  have h5 : Nat.find h2 ≤ J := Nat.find_min' h2 ⟨hJ.one_le, h0⟩
  refine ⟨Nat.find h2, h3, h5, h4, ?_⟩
  rcases width_sum α h3 with ⟨-, e⟩ | ⟨h6, e⟩
  · rw [e, mul_one]; exact h1
  · rw [e]
    have h7 := Nat.find_min h2 (show Nat.find h2 - 1 < Nat.find h2 by omega)
    have h8 : s ≤ π * (row α (Nat.find h2 - 1)).A := not_lt.1 fun h => h7 ⟨by omega, h⟩
    exact lt_of_le_of_ne h8 (hs _ (by omega) (by omega))

/-- At the edges ±t_J one string type ends and the other starts, and (5.30) gives the two lines. -/
theorem step_last (hJ : Complete α J) (h : Jumps α J ρ m) (e : LineEnds α J ρ τ m) :
    lineM m (((π + π * (row α J).A : ℝ) : Circ) - ((π*α : ℝ) : Circ)) + exitM α J ρ τ (-((π + π * (row α J).A : ℝ) : Circ)) =
      lineM m (((π + π * (row α J).A : ℝ) : Circ) + ((π*α : ℝ) : Circ)) + exitM α J ρ τ ((π + π * (row α J).A : ℝ) : Circ) := by
  have j1 := e.up
  have j2 := e.low
  obtain ⟨x1, x2⟩ := exitM_last hJ ρ τ
  have e0 : exitH α (.U J) = π * (1 - (row α J).σ * (row α J).A) := rfl
  have e1 : tU α J = exitH α (.U J) := rfl
  rw [AddCircle.coe_sub, e1] at j1
  rw [AddCircle.coe_add, e1] at j2
  have key : lineM m (((exitH α (.U J) : ℝ) : Circ) - ((π*α : ℝ) : Circ)) + exitM α J ρ τ (-((exitH α (.U J) : ℝ) : Circ)) =
      lineM m (((exitH α (.U J) : ℝ) : Circ) + ((π*α : ℝ) : Circ)) + exitM α J ρ τ ((exitH α (.U J) : ℝ) : Circ) := by
    rw [j1, j2, x1, x2, add_comm]
  rcases Plane.sg_cases α J with hσ | hσ
  · have e2 : ((π + π * (row α J).A : ℝ) : Circ) = -((exitH α (.U J) : ℝ) : Circ) := by
      rw [← AddCircle.coe_neg, e0, hσ]
      exact coe_eq 1 (by push_cast; ring)
    rw [e2]
    refine step_neg h ?_
    rw [neg_neg]
    exact key
  · have e2 : ((π + π * (row α J).A : ℝ) : Circ) = ((exitH α (.U J) : ℝ) : Circ) := by
      rw [e0, hσ]; congr 1; ring
    rw [e2]
    exact key

/-- At the edge π the two lines are reflections of each other. -/
theorem step_pi (h : Jumps α J ρ m) (τ : ℝ → ℝ) :
    lineM m (((π : ℝ) : Circ) - ((π*α : ℝ) : Circ)) + exitM α J ρ τ (-((π : ℝ) : Circ)) =
      lineM m (((π : ℝ) : Circ) + ((π*α : ℝ) : Circ)) + exitM α J ρ τ ((π : ℝ) : Circ) := by
  have e1 : -((π : ℝ) : Circ) = ((π : ℝ) : Circ) := by
    rw [← AddCircle.coe_neg]; exact coe_eq (-1) (by push_cast; ring)
  have e2 : ((π : ℝ) : Circ) + ((π*α : ℝ) : Circ) = -(((π : ℝ) : Circ) - ((π*α : ℝ) : Circ)) := by
    rw [neg_sub, sub_eq_add_neg, e1, add_comm]
  rw [e2, h.refl, e1]

/-- The equation at the edge π + t for πA_J ≤ t ≤ π. -/
theorem step_rat_pos (hJ : Complete α J) (h : Jumps α J ρ m) (e : LineEnds α J ρ τ m) {t : ℝ}
    (h0 : π * (row α J).A ≤ t) (h1 : t ≤ π) :
    lineM m (((π + t : ℝ) : Circ) - ((π*α : ℝ) : Circ)) + exitM α J ρ τ (-((π + t : ℝ) : Circ)) =
      lineM m (((π + t : ℝ) : Circ) + ((π*α : ℝ) : Circ)) + exitM α J ρ τ ((π + t : ℝ) : Circ) := by
  have hL := hJ.isLen
  rcases h1.eq_or_lt with rfl | h1
  · exact step_zero hL h τ
  by_cases h2 : ∃ r : ℕ, 1 ≤ r ∧ r ≤ J ∧ t = π * (row α r).A
  · obtain ⟨r, h3, h4, rfl⟩ := h2
    rcases h4.eq_or_lt with rfl | h4
    · exact step_last hJ h e
    · exact step_row hL h τ h3 (by exact_mod_cast h4)
  · have h3 : ∀ r : ℕ, 1 ≤ r → r ≤ J → t ≠ π * (row α r).A := fun r h3 h4 h5 => h2 ⟨r, h3, h4, h5⟩
    obtain ⟨r, h4, h5, h6, h7⟩ := exists_row_fin hJ (lt_of_le_of_ne h0 (h3 J hJ.one_le le_rfl).symm) h1 h3
    exact step_flat hL h τ h4 (by exact_mod_cast h5) h6 h7

/-- **The differences of the line measures at rational angles** (13_matching.tex:70-87): at every edge ϑ = πn/s of the grid,
m_{ϑ-a} + Σ_{-t_j=ϑ} ρ_j dx = m_{ϑ+a} + Σ_{t_j=ϑ} ρ_j dx. -/
theorem step_rat (hJ : Complete α J) (h : Jumps α J ρ m) (e : LineEnds α J ρ τ m) (n : ℤ) :
    lineM m (((π * n / ((row α J).u + (row α J).v : ℕ) : ℝ) : Circ) - ((π*α : ℝ) : Circ)) +
        exitM α J ρ τ (-((π * n / ((row α J).u + (row α J).v : ℕ) : ℝ) : Circ)) =
      lineM m (((π * n / ((row α J).u + (row α J).v : ℕ) : ℝ) : Circ) + ((π*α : ℝ) : Circ)) +
        exitM α J ρ τ ((π * n / ((row α J).u + (row α J).v : ℕ) : ℝ) : Circ) := by
  have hπ := Real.pi_pos
  have hA : (row α J).A = 1 / ((row α J).u + (row α J).v : ℕ) := by rw [← hJ.c_eq, hJ.rational.1]
  have hs1 := period_pos hJ
  set s := (row α J).u + (row α J).v with hs
  have hs0 : (0:ℝ) < s := by exact_mod_cast hs1
  obtain ⟨y, k, hy, e0⟩ := exists_rep (π * n / s - π)
  -- the offset is a multiple of π/s
  obtain ⟨l, hl⟩ : ∃ l : ℤ, y * s = l := by
    refine ⟨n - s - 2 * k * s, ?_⟩
    have h1 : π * n = (π * (1 + y + 2 * k)) * s := by
      rw [← div_eq_iff hs0.ne']; linear_combination e0
    have h2 : π * (y * s) = π * (((n - s - 2 * k * s : ℤ)) : ℝ) := by push_cast; linear_combination -h1
    exact mul_left_cancel₀ hπ.ne' h2
  have hl1 : ∀ x : ℝ, ∀ i : ℤ, x * s = i → 0 < x → π * (row α J).A ≤ π * x := fun x i hx hx0 => by
    have h2 : (0:ℝ) < i := by rw [← hx]; positivity
    have h3 : (1:ℝ) ≤ i := by exact_mod_cast (show (0:ℤ) < i by exact_mod_cast h2)
    rw [hA]
    refine mul_le_mul_of_nonneg_left ?_ hπ.le
    rw [div_le_iff₀ hs0, hx]; exact h3
  have e1 : ((π * n / s : ℝ) : Circ) = ((π + π * y : ℝ) : Circ) := coe_eq k (by linear_combination e0)
  rw [abs_le] at hy
  rw [e1]
  rcases lt_trichotomy y 0 with h2 | h2 | h2
  · have h3 := step_rat_pos hJ h e (t := π * -y) (hl1 (-y) (-l) (by push_cast; linear_combination -hl) (by linarith))
      (by nlinarith [hy.1])
    have e2 : ((π + π * -y : ℝ) : Circ) = -((π + π * y : ℝ) : Circ) := by
      rw [← AddCircle.coe_neg]; exact coe_eq 1 (by push_cast; ring)
    rw [e2] at h3
    exact step_neg h h3
  · rw [h2, mul_zero, add_zero]
    exact step_pi h τ
  · exact step_rat_pos hJ h e (hl1 y l hl h2) (by nlinarith [hy.2])

/-! ### The two orbits -/

/-- The line at π + π/s + a from (5.30) and reflection: the density ρ₊ for σ_J = 1, ρ₋ for σ_J = -1. -/
theorem base_line (hJ : Complete α J) (h : Jumps α J ρ m) (e : LineEnds α J ρ τ m) :
    lineM m ((π + (π * (row α J).c + π*α) : ℝ) : Circ) = Plane.dens (if (row α J).σ = 1 then ρ J else τ) := by
  have e0 : tU α J = π * (1 - (row α J).σ * (row α J).c) := by rw [hJ.c_eq]; rfl
  rcases Plane.sg_cases α J with hσ | hσ
  · rw [ite_eq_left hσ, ← e.up, ← h.refl, e0, hσ, ← AddCircle.coe_neg]
    congr 1
    exact coe_eq (-1) (by push_cast; ring)
  · rw [ite_eq_right (by rw [hσ]; norm_num), ← e.low, e0, hσ]
    congr 2
    ring

section Rat
variable [IsFiniteMeasure m] (hJ : Complete α J) (C : Plane.Competitor α J T ρ τ) (h : Jumps α J ρ m) (e : LineEnds α J ρ τ m)
include hJ C h e

/-- **Δ_{ϑ-a} = Δ_{ϑ+a} at every edge of the grid** (13_matching.tex:86-87). -/
theorem diff_step_rat [IsFiniteMeasure (strJ α J ρ τ)] (n : ℤ) :
    lineD m (strJ α J ρ τ) (((π * n / ((row α J).u + (row α J).v : ℕ) : ℝ) : Circ) - ((π*α : ℝ) : Circ)) =
      lineD m (strJ α J ρ τ) (((π * n / ((row α J).u + (row α J).v : ℕ) : ℝ) : Circ) + ((π*α : ℝ) : Circ)) := by
  have f1 := exitM_fin hJ.isLen C ((π * n / ((row α J).u + (row α J).v : ℕ) : ℝ) : Circ)
  have f2 := exitM_fin hJ.isLen C (-((π * n / ((row α J).u + (row α J).v : ℕ) : ℝ) : Circ))
  exact diff_of_step (step_rat hJ h e n) (str_step α J ρ τ _)

/-- Δ is constant on the orbits of the grid under the translation by 2a. -/
theorem diff_orbit [IsFiniteMeasure (strJ α J ρ τ)] (n k : ℤ) :
    lineD m (strJ α J ρ τ) (((π * n / ((row α J).u + (row α J).v : ℕ) : ℝ) : Circ) + ((k * (2 * (π*α)) : ℝ) : Circ)) =
      lineD m (strJ α J ρ τ) ((π * n / ((row α J).u + (row α J).v : ℕ) : ℝ) : Circ) := by
  obtain ⟨-, p, hp, -⟩ := hJ.rational
  have hs1 := period_pos hJ
  have step : ∀ k : ℤ, lineD m (strJ α J ρ τ) (((π * n / ((row α J).u + (row α J).v : ℕ) : ℝ) : Circ) +
      ((k * (2 * (π*α)) : ℝ) : Circ)) = lineD m (strJ α J ρ τ) (((π * n / ((row α J).u + (row α J).v : ℕ) : ℝ) : Circ) +
        (((k + 1 : ℤ) * (2 * (π*α)) : ℝ) : Circ)) := fun k => by
    have h1 := diff_step_rat hJ C h e (n + (2 * k + 1) * p)
    have e1 : π * ((n + (2 * k + 1) * p : ℤ) : ℝ) / ((row α J).u + (row α J).v : ℕ) =
        π * n / ((row α J).u + (row α J).v : ℕ) + (2 * k + 1) * (π*α) := by
      have h2 : (2 * (k:ℝ) + 1) * (π*α) = (2 * k + 1) * (π * (p / ((row α J).u + (row α J).v : ℕ))) := by rw [← hp]
      rw [h2]
      push_cast; ring
    rw [e1, ← AddCircle.coe_sub, ← AddCircle.coe_add] at h1
    rw [← AddCircle.coe_add, ← AddCircle.coe_add]
    convert h1 using 3
    · ring
    · push_cast; ring
  induction k with
  | zero => simp
  | succ k ih => rw [← ih]; exact (step k).symm
  | pred k ih =>
    rw [← ih, step (-(k:ℤ) - 1), sub_add_cancel]

/-- **The line measures at rational angles** (13_matching.tex:79-87): a finite measure that satisfies (5.29) in the rows below the
terminal pair, (5.30), and vanishes at π - a has at every height πn/s of the grid the restriction Σ_{θ_{j,k}=πn/s} ρ_j dx. -/
theorem lines_rat (n : ℤ) :
    lineM m ((π * n / ((row α J).u + (row α J).v : ℕ) : ℝ) : Circ) =
      lineM (strJ α J ρ τ) ((π * n / ((row α J).u + (row α J).v : ℕ) : ℝ) : Circ) := by
  have hf := strJ_fin hJ C
  have hπ := Real.pi_pos
  obtain ⟨hc, p, hp, -⟩ := hJ.rational
  have hs0 : (((row α J).u + (row α J).v : ℕ) : ℝ) ≠ 0 := by
    have := period_pos hJ
    exact_mod_cast (by omega : (row α J).u + (row α J).v ≠ 0)
  have e' := str_ends hJ ρ τ
  have h' : Jumps α J ρ (strJ α J ρ τ) := str_jumps hJ.isLen ρ τ
  have zero : ∀ θ : Circ, lineM m θ = lineM (strJ α J ρ τ) θ → lineD m (strJ α J ρ τ) θ = 0 := fun θ h1 => by
    unfold lineD
    rw [Measure.toSignedMeasure_congr h1, sub_self]
  -- both base points are points of the grid
  have move : ∀ θ : ℝ, ∀ l : ℤ, θ * ((row α J).u + (row α J).v : ℕ) = π * l →
      lineM m (θ : Circ) = lineM (strJ α J ρ τ) (θ : Circ) → ∀ k : ℤ,
        lineD m (strJ α J ρ τ) ((θ : Circ) + ((k * (2 * (π*α)) : ℝ) : Circ)) = 0 := fun θ l hl h1 k => by
    have h2 := diff_orbit hJ C h e l k
    rw [← hl, mul_div_cancel_right₀ _ hs0] at h2
    rw [h2, zero _ h1]
  have hα : α * ((row α J).u + (row α J).v : ℕ) = p := by
    have h1 := (eq_div_iff hs0).1 hp
    exact h1
  have hc' : (row α J).c * ((row α J).u + (row α J).v : ℕ) = 1 := (eq_div_iff hs0).1 hc
  refine lineD_zero ?_
  obtain ⟨k, hk | hk⟩ := grid_cover hJ n
  · rw [hk]
    exact move _ (((row α J).u + (row α J).v : ℕ) - p) (by push_cast at hα ⊢; linear_combination (-π) * hα)
      (by rw [e.pi, e'.pi]) k
  · rw [hk]
    exact move _ (((row α J).u + (row α J).v : ℕ) + 1 + p) (by push_cast at hα hc' ⊢; linear_combination π * hα + π * hc')
      (by rw [base_line hJ h e, base_line hJ h' e']) k

end Rat

#print axioms exists_row_fin
#print axioms step_rat
#print axioms diff_step_rat
#print axioms lines_rat

end XXZ.AnnalsGibbs.TBA.Original
end
