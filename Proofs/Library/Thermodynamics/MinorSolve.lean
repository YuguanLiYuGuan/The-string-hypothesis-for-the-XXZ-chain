import XXZ.PhaseFourMinorChain
import XXZ.PhaseFourMinorFamilies

/-! Solution of the combined triangular part in Step 70, §4.2,
and insertion of the scattering matrix in the centre block. -/
noncomputable section
open Matrix
namespace XXZ.Step70.Volume
variable {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
    (d : I → ℕ)

abbrev Index (d : I → ℕ) (J : Type) := (J ⊕ I) ⊕ Mark d

def blockTriangular (l : I → ℂ) (B : Matrix I J ℂ) (Y : Matrix (Mark d) (J ⊕ I) ℂ) :
    Matrix (Index d J) (Index d J) ℂ :=
  fromBlocks (fromBlocks (-1) 0 B (diagonal l)) 0 Y (1-precede d)

def triBound (d : I → ℕ) (J : Type) [Fintype J] (p r : ℝ) :=
  triCost (J ⊕ I) (Mark d) (triCost J I 1 p⁻¹ r) 1 r

theorem solve {l : I → ℂ} {B : Matrix I J ℂ} {Y : Matrix (Mark d) (J ⊕ I) ℂ}
    {p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    (hl : ∀ i, p ≤ ‖l i‖) (hb : Entry B r) (hy : Entry Y r) :
    ∃ F, F * blockTriangular d l B Y = 1 ∧ Entry F (triBound d J p r) := by
  have h := spacing (I:=J)
  have g := phase l hp hl
  obtain ⟨Z,hz,he⟩ := lower_solve h.1 g.1 zero_le_one (inv_nonneg.mpr hp.le) hr h.2 g.2 hb
  have hx : 0 ≤ triCost J I 1 p⁻¹ r := by unfold triCost;positivity
  exact lower_solve hz (recover_chain d) hx zero_le_one hr he (collect_bound d) hy

def centreInsert (d : I → ℕ) (J : Type) (G : Matrix I I ℂ) : Matrix (Index d J) (Index d J) ℂ :=
  fromBlocks (fromBlocks 0 0 0 G) 0 0 0

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem insert_decomp {G : Matrix I I ℂ} {r : ℕ} {q e : ℝ} (hq : 0 ≤ q) (he : 0 ≤ e)
    (h : Series.Decomp G r 1 q e) : Series.Decomp (centreInsert d J G) r 1 q e := by
  obtain ⟨W,Z,hW,hZ,h⟩ := h
  refine ⟨fromRows (fromRows 0 W) 0, fromCols (fromCols 0 Z) 0, ?_, ?_, ?_⟩
  · rintro ((i|i)|i) j
    · change ‖(0:ℂ)‖ ≤ 1;simp
    · exact hW i j
    · change ‖(0:ℂ)‖ ≤ 1;simp
  · rintro i ((j|j)|j)
    · change ‖(0:ℂ)‖ ≤ q;simpa
    · exact hZ i j
    · change ‖(0:ℂ)‖ ≤ q;simpa
  unfold centreInsert
  rw [fromRows_mul_fromCols,fromRows_mul_fromCols]
  simp only [Matrix.mul_zero,Matrix.zero_mul]
  rintro ((i|i)|i) ((j|j)|j)
  all_goals first | exact h i j | exact (by change ‖(0:ℂ)-0‖ ≤ e;simpa)

end XXZ.Step70.Volume
end
