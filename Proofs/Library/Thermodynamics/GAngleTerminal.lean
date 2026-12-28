import XXZ.PhaseFourGAngleMass

/-! Step 68 (13) and Step 70 §5.1. The two last rows occur only at
a rational tie. They share a column, but each contributes to R. -/
noncomputable section
open Real Set MeasureTheory
namespace XXZ.Step70.Angles

variable {α : ℝ} {r s : ℕ}

theorem state_tie_or_size (α : ℝ) (n : ℕ) :
    (state α n).a α = (state α n).b α ∨ n+2 ≤ (state α n).u + (state α n).v := by
  induction n with
  | zero => exact Or.inr (by simp [state,Pair.start])
  | succ n ih =>
    rw [state]
    by_cases he : (state α n).a α = (state α n).b α
    · left
      simp [Pair.advance,he]
    · right
      have h' := ih.resolve_left he
      have h := (state α n).advance_size he
      omega

theorem state_tie (hα : α ∈ Ioo (0:ℝ) 1) (hs : 0 < s) (he : α*s = r) :
    (state α s).a α = (state α s).b α := by
  have h := (state α s).sum_le_den (state_active hα s) hs he
  exact (state_tie_or_size α s).resolve_right (by omega)

theorem rational_lengths (hα : α ∈ Ioo (0:ℝ) 1) (hs : 0 < s) (he : α*s = r)
    (hr : Nat.Coprime r s) : (state α s).u + (state α s).v = s :=
  (state α s).tie_den (state_active hα s) hs he hr (state_tie hα hs he)

def terminalDensity (u v s : ℕ) (x : ℝ) :=
  (2*(v:ℝ)/((s:ℝ)*u)) * densityKernel (1/(s:ℝ)) x

def centerDensity (s : ℕ) (x : ℝ) := 4/(s:ℝ)*densityKernel (1/(s:ℝ)) x

private theorem inv_den_lt (hs : 1 < s) : |1/(s:ℝ)| < 1 := by
  rw [abs_of_pos (by positivity),div_lt_one (by positivity)]
  exact_mod_cast hs

theorem terminalDensity_data {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hs : 1 < s) :
    Integrable (terminalDensity u v s) ∧ (∀ x, 0 < terminalDensity u v s x) ∧
    (u:ℝ)*(∫ x, terminalDensity u v s x) = 2*v/(s:ℝ)^2 := by
  refine ⟨(densityKernel_integrable (inv_den_lt hs)).const_mul _,?_,?_⟩
  · intro x
    exact mul_pos (by positivity) (densityKernel_pos ⟨by positivity,
      (le_abs_self _).trans_lt (inv_den_lt hs)⟩ x)
  · unfold terminalDensity
    rw [integral_const_mul,densityKernel_integral (inv_den_lt hs)]
    field_simp

theorem centerDensity_data (hs : 1 < s) :
    Integrable (centerDensity s) ∧ (∀ x, 0 < centerDensity s x) ∧
    (∫ x, centerDensity s x) = 4/(s:ℝ)^2 := by
  refine ⟨(densityKernel_integrable (inv_den_lt hs)).const_mul _,?_,?_⟩
  · intro x
    exact mul_pos (by positivity) (densityKernel_pos ⟨by positivity,
      (le_abs_self _).trans_lt (inv_den_lt hs)⟩ x)
  · unfold centerDensity
    rw [integral_const_mul,densityKernel_integral (inv_den_lt hs)]
    field_simp

def terminalMass (p : Pair) (s : ℕ) : ℝ :=
  (p.u:ℝ) * (∫ x, terminalDensity p.u p.v s x) +
    (p.v:ℝ) * (∫ x, terminalDensity p.v p.u s x)

theorem terminalMass_eq (p : Pair) (h : p.u+p.v = s) :
    terminalMass p s = 2/(s:ℝ) := by
  have hs : 1 < s := by have := p.hu; have := p.hv; omega
  rw [terminalMass,(terminalDensity_data p.hu p.hv hs).2.2,
    (terminalDensity_data p.hv p.hu hs).2.2,← add_div,← mul_add,add_comm (p.v:ℝ),
    ← Nat.cast_add,h]
  field_simp

theorem rational_mass_total (hα : α ∈ Ioo (0:ℝ) 1) (hs : 0 < s) (he : α*s = r)
    (hr : Nat.Coprime r s) :
    (∑ i ∈ Finset.range s, rowMass α i) + terminalMass (state α s) s = 2 - 2/(s:ℝ) := by
  have h := rational_lengths hα hs he hr
  rw [mass_used hα,terminalMass_eq _ h,Pair.remainder,remainingMass,← Nat.cast_add,h]
  ring

theorem rational_mass_tail_le (hα : α ∈ Ioo (0:ℝ) 1) (hs : 0 < s) (he : α*s = r)
    (hr : Nat.Coprime r s) (n : ℕ) :
    (∑ i ∈ Finset.range s, rowMass α i) + terminalMass (state α s) s -
      (∑ i ∈ Finset.range n, rowMass α i) ≤ (state α n).remainder := by
  rw [rational_mass_total hα hs he hr,mass_used hα]
  linarith [show (0:ℝ) < 2/(s:ℝ) by positivity]

end XXZ.Step70.Angles
