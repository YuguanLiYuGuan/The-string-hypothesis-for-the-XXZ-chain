import FnSpinEnergy

/-! Subtracting the conditional mean at a single site. The formulas have
positive denominators even when a record has zero amplitude. -/
noncomputable section
open scoped Classical
namespace XXZ.AnnalsGibbs.Original.UnrestrictedRecord
open Step61.Site.Fusion.Spin.Pass
variable {L : ℕ}

def spinConstant (b z Δ : ℝ) := (1 / (1 + Real.exp (|z| + |b * Δ| * 2))) ^ 2

theorem spinConstant_pos (b z Δ : ℝ) : 0 < spinConstant b z Δ := by
  unfold spinConstant
  positivity

namespace SpinVariance

variable {B : Fin L → UnrestrictedRecord} {i j : Fin L}

def centered (b z Δ : ℝ) (B : Fin L → UnrestrictedRecord) (i : Fin L) (x : Bits L) : ℝ :=
  direction i x / (1 + Real.exp (energyDiff b z Δ B i x))

theorem centered_eq (b z Δ : ℝ) (B : Fin L → UnrestrictedRecord) (i : Fin L) (x : Bits L) :
    centered b z Δ B i x = direction i x * Real.exp (exponentOn b z Δ (flip i x) B) /
      (Real.exp (exponentOn b z Δ x B) + Real.exp (exponentOn b z Δ (flip i x) B)) := by
  rw [centered,energyDiff,Real.exp_sub]
  field_simp
  ring

theorem centered_other (b z Δ : ℝ) (B : Fin L → UnrestrictedRecord) (x : Bits L)
    (hne : i ≠ j) (h1 : i.val + 1 ≠ j.val) (h2 : j.val + 1 ≠ i.val) :
    centered b z Δ B i (flip j x) = centered b z Δ B i x := by
  simp only [centered,energyDiff_flip b z Δ B x hne h1 h2,direction,flip_other hne]

theorem direction_flip (i : Fin L) (x : Bits L) : direction i (flip i x) = -direction i x := by
  cases h : x i <;> simp [direction,h]

theorem centered_diff (b z Δ : ℝ) (B : Fin L → UnrestrictedRecord) (i : Fin L) (x : Bits L) :
    centered b z Δ B i x - centered b z Δ B i (flip i x) = direction i x := by
  rw [centered_eq,centered_eq,flip_flip,direction_flip,add_comm (Real.exp (exponentOn b z Δ (flip i x) B))]
  field_simp
  ring

theorem centered_skew (b z Δ : ℝ)
    (hi : records B i.val = vacuum ∧ records B (i.val+1) = vacuum) (x : Bits L) :
    amplitude b z Δ (flip i x) (flip i x) B * centered b z Δ B i (flip i x) =
      -(amplitude b z Δ x x B * centered b z Δ B i x) := by
  have h : Accept (flip i x) (flip i x) B ↔ Accept x x B := by
    refine ⟨fun hf => ?_,accept_flip hi⟩
    simpa only [flip_flip] using accept_flip hi hf
  simp only [amplitude,h]
  split
  · rw [centered_eq,centered_eq,flip_flip,direction_flip,
      add_comm (Real.exp (exponentOn b z Δ (flip i x) B))]
    ring
  · simp

theorem centered_bound (b z Δ : ℝ)
    (hi : records B i.val = vacuum ∧ records B (i.val+1) = vacuum) (x : Bits L) :
    spinConstant b z Δ * amplitude b z Δ x x B ≤
      amplitude b z Δ x x B * (centered b z Δ B i x)^2 := by
  by_cases hx : Accept x x B
  · rw [mul_comm (spinConstant b z Δ)]
    apply mul_le_mul_of_nonneg_left _ (spin_amplitude_nonneg b z Δ x B)
    have hd : |direction i x| = 1 := by unfold direction; split <;> simp
    rw [spinConstant, sq_le_sq, abs_of_pos (by positivity : 0 < 1 /
      (1 + Real.exp (|z| + |b * Δ| * 2))),centered,abs_div,hd,
      abs_of_pos (by positivity : 0 < 1 + Real.exp (energyDiff b z Δ B i x))]
    exact one_div_le_one_div_of_le (by positivity)
      (add_le_add le_rfl (Real.exp_le_exp.mpr (energyDiff_bound b z Δ hi hx)))
  · simp [amplitude,hx]

end SpinVariance
end XXZ.AnnalsGibbs.Original.UnrestrictedRecord
end
