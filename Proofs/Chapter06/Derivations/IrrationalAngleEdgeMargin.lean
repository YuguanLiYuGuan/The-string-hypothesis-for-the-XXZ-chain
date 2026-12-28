import AFOSixTerminal
import AFOSixMargin

/-! Common margins for the actual lists of ordinary and terminal arcs. -/
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal
namespace XXZ.AnnalsGibbs.TBA.Original.AF
open Lim Seg Plane Ang Ang.Tie Har Trunc
open Axis (Cyl VC mC)
variable {α : ℝ} {Λ : ℕ∞}

variable {x₁ x₂ : ℝ}

/-- A single open rectangle for the entire list, before choosing h. -/
def UniformGap (α : ℝ) (μ : Measure Cyl) (B : Finset (ℂ × ℕ × ℕ)) (x₁ x₂ : ℝ) : Prop :=
  ∃ ε > 0, (∀ q ∈ B, ∀ w ∈ Rect x₁ x₂ 0 ε, (w + q.1).re ≠ 0) ∧
    ∀ q ∈ B, ∀ k, q.2.1 < k → k < q.2.2 → ∀ᵐ w : ℂ, w ∈ Rect x₁ x₂ 0 ε → ε ≤ gap α μ q k w

/-- At an irrational angle only differences are used, also at z = 0. -/
theorem rowsN_gap (hL : IsLen α ⊤) (b : ℝ) {z : ℝ} (hz : z ≤ 0) (h12 : x₁ ≤ x₂)
    (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) (N : ℕ) :
    UniformGap α (cylE α b z) (rowsN α N) x₁ x₂ := by
  have hr := (string_potential hL b z).1
  rw [cylE_eq hL b z] at hr ⊢
  have _ := cylT_fin hL (eqComp hL b z)
  have hμ : (cylT α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z)).map reflCyl =
    cylT α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z) := cylT_refl _ _ _ _
  refine finite_gap (dV_irr hL b z) h12 hx fun q hq => ?_
  obtain ⟨j, ⟨hj,-⟩, hq'⟩ := mem_rowsN.mp hq
  exact AF.ordinary hL b hz hμ hr (dV_irr hL b z)
    (fun _ h => offG_mem hL h) (fun _ h1 h => tU_mem hL h1 h) hj le_top hq'

/-- At a rational angle the same rectangle covers both choices of origin. -/
theorem rowsJ_gap {J : ℕ} (hJ : Complete α J) (b : ℝ) {z : ℝ} (hz : z ≤ 0) (h12 : x₁ ≤ x₂)
    (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) :
    UniformGap α (cylE α b z) (rowsJ α J) x₁ x₂ := by
  have hL := hJ.isLen
  have hμ : (cylE α b z).map reflCyl = cylE α b z := by rw [cylE_eq hL b z]; exact cylT_refl _ _ _ _
  have _ : IsFiniteMeasure (cylE α b z) := by rw [cylE_eq hL]; exact cylT_fin hL (eqComp hL b z)
  obtain ⟨hr,hp⟩ := string_potential hL b z
  have hd := dV_pot (α := α) (hp (Or.inl (ENat.natCast_ne_top J))).1
  refine finite_gap hd h12 hx fun q hq => ?_
  rcases mem_rowsJ.mp hq with ⟨j,⟨hj,hj'⟩,hq'⟩ | hq'
  · exact AF.ordinary hL b hz hμ hr hd (fun _ _ => mem_univ _) (fun _ _ _ => mem_univ _) hj (Nat.cast_le.mpr hj') hq'
  · exact AF.terminal hJ b hz hμ hr hd hq'

#print axioms rowsN_gap
#print axioms rowsJ_gap
end XXZ.AnnalsGibbs.TBA.Original.AF
