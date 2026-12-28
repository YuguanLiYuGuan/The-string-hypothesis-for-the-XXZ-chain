import AnnalsGibbs.ClaudeTBAGreen

/-! Annals 2ceadfc, 08_easyplane.tex 586–589. -/
noncomputable section
open MeasureTheory BoundedContinuousFunction
open scoped Classical

namespace XXZ.AnnalsGibbs.TBA.Plane.Competitor

/-- Integrate a single ordinary density equation. At the first row the mass
of the incoming point measure is one. The next row may be terminal. -/
theorem integrated_ordinary_row {α : ℝ} {N : ℕ∞} {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}
    (hL : IsLen α N) (C : Competitor α N T ρ τ) {i : ℕ}
    (hi : 1 ≤ i) (ho : (i : ℕ∞) < N) :
    2 * (∫ x, ρ i x) =
      (if i = 1 then 1 else ∫ x, holes N T ρ τ (i-1) x) -
      (2 - if (row α i).sw then 1 else 0) * (∫ x, holes N T ρ τ i x) +
      (row α (i+1)).σ * (row α i).σ * ∫ x, holes N T ρ τ (i+1) x := by
  have hH : ∀ k : ℕ, 1 ≤ k → (k:ℕ∞) ≤ N → Integrable (holes N T ρ τ k) :=
    fun _ h₁ h₂ => C.int_H h₁ h₂
  have hp := (pair_KPt hL hH (const ℝ 1) hi ho.le).2
  have hc := hL.c_pos hi ho.le
  have hc' := hL.c_pos (show 1 ≤ i+1 by omega) (hL.succ_le ho)
  simp only [ite_eq_left ho, (half_sP hc).conv_const, (half_sP hc').conv_const,
    const_apply, one_mul, mul_one, integral_mul_const] at hp
  have ht : (∫ x, T i x) = (if i = 1 then 1/2 else 0) +
      ∫ x, KPt α N (holes N T ρ τ) i x := by
    rw [integral_congr_ae (C.eq i hi ho.le)]
    by_cases h : i = 1
    · simp only [ite_eq_left h]
      rw [integral_add (den_sP hL.pos).int (KPt_int hL hH hi ho.le), integral_sP hL.pos]
    · simp only [ite_eq_right h, zero_add]
  have hh := C.mass_H hi ho.le
  rw [ite_eq_right ho.ne, add_zero, ht, hp] at hh
  by_cases hs : (row α i).sw
  · simp only [ite_eq_left hs, (half_dP hc hs.1).conv_const, integral_mul_const] at hh ⊢
    split_ifs at hh ⊢ <;> first | omega | linarith
  · simp only [ite_eq_right hs] at hh ⊢
    split_ifs at hh ⊢ <;> first | omega | linarith

#print axioms integrated_ordinary_row
end XXZ.AnnalsGibbs.TBA.Plane.Competitor

