import XXZProofs.AngleColumn

/-!
The relations of neighbouring rows, 08_easyplane.tex:233-237, for the columns of `ColPlane` (`StepsAngleCol`) at a rational angle
α = p/s, 0 < α ≤ 1/2: n ≥ 0 temperature pairs, with or without one extra pair of a dimension D_k of the table, z real.

With G_D(y) = log(𝒯̃_D(y; λ)/𝒯̃_D(y; 0)), w_j = δh_j - R_j and 2C_bG(x) = G(x + iπb) + G(x - iπb), each G_D on the line with the
phase φ_D, `neighbours_plane` states the relations that the preceding and the next row give, for all λ in one neighbourhood of 0,
all rows and all real x.  The relations for w_j and δl_j before them (226-231) and the elimination after them (238-243) are the
fields `width`, `level`, `last` and `elim` of `ElimP` in `elim_plane`; "for v > 1 the width at creation is at least πA" is the
first part of `Plane.lengths`.  There is no premise on the columns.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Distinct.ColumnTrace
open Plane Src
open StringsIX.QtmClose (Angle)

/-- 2C_bG_D(x) = G_D(x + iπb) + G_D(x - iπb) for G_D = log(𝒯̃_D(·; λ)/𝒯̃_D(·; 0)) on the line with the phase φ. -/
def twoC {n : ℕ} (Tr : ℕ → (Fin n → ℂ) → ℂ → ℂ) (lam : Fin n → ℂ) (D : ℕ) (φ b x : ℝ) : ℂ :=
  Column.GD Tr D lam (x + (π * b : ℝ) * Complex.I + φ * Complex.I) +
    Column.GD Tr D lam (x - (π * b : ℝ) * Complex.I + φ * Complex.I)

/-- The triples of row j + 1 and their phases: (u,v) = (D,v), (φ_D,φ_v) without and (v,D), (φ_v,φ_D) with an interchange. -/
theorem next_row {α : ℝ} (h : α ≤ 1/2) (j : ℕ) :
    ((row α j).c ≤ (row α j).d → (row α (j+1)).u = dimD α j ∧ (row α (j+1)).v = (row α j).v ∧ (row α (j+1)).A = (row α j).d ∧
      (row α (j+1)).c = (row α j).c ∧ phU α (j+1) = phD α j ∧ phV α (j+1) = phV α j) ∧
    ((row α j).d < (row α j).c → (row α (j+1)).u = (row α j).v ∧ (row α (j+1)).v = dimD α j ∧ (row α (j+1)).A = (row α j).c ∧
      (row α (j+1)).c = (row α j).d ∧ phU α (j+1) = phV α j ∧ phV α (j+1) = phD α j) := by
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · have e : row α (j+1) = ⟨(row α j).u + (row α j).v, (row α j).d, (row α j).σ, (row α j).v, (row α j).c⟩ := by
      rw [row_succ h, Step.next_not _ (not_lt.2 hs)]
    refine ⟨by rw [e]; rfl, by rw [e], by rw [e], by rw [e], ?_, ?_⟩
    · unfold phD phU phV tU; rw [e]; simp only [Step.d]; push_cast; ring
    · unfold phV; rw [e]
  · have e : row α (j+1) = ⟨(row α j).v, (row α j).c, -(row α j).σ, (row α j).u + (row α j).v, (row α j).d⟩ := by
      rw [row_succ h, Step.next_sw _ hs]
    refine ⟨by rw [e], by rw [e]; rfl, by rw [e], by rw [e], ?_, ?_⟩
    · unfold phU phV tU; rw [e]; ring
    · unfold phD phU phV tU; rw [e]; simp only [Step.d]; push_cast; ring

section
variable {α : ℝ} {J : ℕ} {a : Angle} {n : ℕ} {z : ℝ} {k : Fin n → ℕ} {x₀ : Fin n → ℝ} {T Tr : ℕ → (Fin n → ℂ) → ℂ → ℂ}

/-- **The relations of neighbouring rows** (08_easyplane.tex:234-237), for all λ in one neighbourhood of 0 and all real x, with
w_j = δh_j - R_j.  The preceding row gives 2C_cG_u = ε_jw_{j-1} + 2C_AG_v, where ε_j = -1 if the triples were interchanged and
ε_j = 1 otherwise: for j = 1, where w_0 = 0 and u = v = 1, both sides vanish since G_1 = 0, and for 2 ≤ j ≤ J_* this is the second
statement, written for the row j + 1.  The next row gives, for j < J_*, 2C_cG_{D+v} = w_{j+1} + 2C_{d-c}G_v if d ≥ c, and
2C_dG_{D+v} = w_{j+1} + 2C_{c-d}G_D if d < c. -/
theorem neighbours_plane (hC : Complete α J) (ha : a.t = π * α) (h : ColPlane α a z k x₀ T Tr) :
    ∀ᶠ lam in 𝓝 (0 : Fin n → ℂ), ∀ x : ℝ,
      ((row α 1).u = 1 ∧ (row α 1).v = 1 ∧ ∀ φ b : ℝ, twoC Tr lam 1 φ b x = 0) ∧
      (∀ j, 1 ≤ j → j+1 ≤ J → twoC Tr lam (row α (j+1)).u (phU α (j+1)) (row α (j+1)).c x =
        (if (row α j).c ≤ (row α j).d then 1 else -1) * (dhP α J a.p z k x₀ Tr j lam x - sumR α k x₀ j lam x) +
          twoC Tr lam (row α (j+1)).v (phV α (j+1)) (row α (j+1)).A x) ∧
      ∀ j, 1 ≤ j → j < J → ((row α j).c ≤ (row α j).d →
          twoC Tr lam (dimD α j + (row α j).v) (phD α j + phV α j - π) (row α j).c x =
            dhP α J a.p z k x₀ Tr (j+1) lam x - sumR α k x₀ (j+1) lam x +
              twoC Tr lam (row α j).v (phV α j) ((row α j).d - (row α j).c) x) ∧
        ((row α j).d < (row α j).c →
          twoC Tr lam (dimD α j + (row α j).v) (phD α j + phV α j - π) (row α j).d x =
            dhP α J a.p z k x₀ Tr (j+1) lam x - sumR α k x₀ (j+1) lam x +
              twoC Tr lam (dimD α j) (phD α j) ((row α j).c - (row α j).d) x) := by
  have h2 := hC.le_half
  filter_upwards [(elim_plane hC ha h).1] with lam E x
  have W : ∀ j, 1 ≤ j → j ≤ J → dhP α J a.p z k x₀ Tr j lam x - sumR α k x₀ j lam x =
      twoC Tr lam (dimD α j) (phD α j) (row α j).c x - twoC Tr lam (row α j).v (phV α j) (row α j).d x :=
    fun j h3 h4 => E.1.width j h3 h4 x
  refine ⟨⟨rfl, rfl, fun φ b => by unfold twoC; rw [E.1.one, E.1.one, add_zero]⟩, fun j h3 h4 => ?_, fun j h3 h4 => ?_⟩
  · rw [W j h3 (by omega)]
    split_ifs with hs
    · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := (next_row h2 j).1 hs
      rw [e1, e2, e3, e4, e5, e6]; ring
    · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := (next_row h2 j).2 (not_le.1 hs)
      rw [e1, e2, e3, e4, e5, e6]; ring
  · obtain ⟨g1, g2⟩ := next_phase h2 h3
    rw [W (j+1) (by omega) h4, g1, g2]
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := (next_row h2 j).1 hs
      rw [show (row α (j+1)).d = (row α j).d - (row α j).c by rw [Step.d, e3, e4], e2, e4, e6]; ring
    · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := (next_row h2 j).2 hs
      rw [show (row α (j+1)).d = (row α j).c - (row α j).d by rw [Step.d, e3, e4], e2, e4, e6]; ring
end

#print axioms neighbours_plane
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
