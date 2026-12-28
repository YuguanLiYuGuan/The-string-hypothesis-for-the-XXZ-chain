import AnnalsGibbs.ClaudeTBAThm71

/-!
The example after Theorem 7.1: at Δ = 0, that is πα = π/2, both lengths are one, a_- = -a_+, all
kernels B_ij vanish, T_± = 1/(2π cosh x) and ℓ_± = ±2b/cosh x - z.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Plane
open Species

theorem isLen_half : IsLen (1/2) ((1:ℕ):ℕ∞) where
  pos := by norm_num
  le_half := le_rfl
  d_pos j h1 h2 := by
    have : j < 1 := by exact_mod_cast h2
    omega
  last J hJ := by
    obtain rfl : J = 1 := by exact_mod_cast hJ.symm
    refine ⟨le_rfl, ?_⟩
    change (1 - 1/2 : ℝ) - 1/2 = 0
    norm_num

theorem B_half (i j : Sp ((1:ℕ):ℕ∞)) (x : ℝ) : B (1/2) i j x = 0 := by
  obtain ⟨m1, h1⟩ := i.1.phase_int (α := 1/2)
  obtain ⟨m2, h2⟩ := j.1.phase_int (α := 1/2)
  have hl : ∀ i : Sp ((1:ℕ):ℕ∞), i.1.len (1/2) = 1 := by
    rintro ⟨i, hi⟩
    cases i with
    | U i =>
      obtain rfl : i = 1 := le_antisymm (by exact_mod_cast hi.2) hi.1
      rfl
    | V i =>
      obtain rfl : i = 1 := by exact_mod_cast hi.2
      rfl
  unfold B bK
  refine Finset.sum_eq_zero fun l _ => mul_eq_zero_of_right _ ?_
  unfold aK
  have e : i.1.phase (1/2) + j.1.phase (1/2) +
      ((|((i.1.len (1/2) : ℕ):ℤ) - (j.1.len (1/2) : ℕ)| + 2 * (l:ℤ) : ℤ) : ℝ) * (π * (1/2)) =
      ((m1 + m2 + l : ℤ) : ℝ) * π := by
    rw [h1, h2, hl, hl]; push_cast; simp; ring
  rw [e, Real.sin_int_mul_pi, zero_div]

/-- The example at a = π/2. -/
theorem example_half (b : ℝ) {z : ℝ} (hz : z ≤ 0) :
    len (1/2) = ((1:ℕ):ℕ∞) ∧ (U 1).len (1/2) = 1 ∧ (V 1).len (1/2) = 1 ∧
      (∀ x, (V 1).a (1/2) x = - (U 1).a (1/2) x) ∧
      (∀ (i j : Sp ((1:ℕ):ℕ∞)) x, B (1/2) i j x = 0) ∧
      (∀ x, TS (1/2) b z (U 1) x = 1 / (2 * π * Real.cosh x) ∧
        TS (1/2) b z (V 1) x = 1 / (2 * π * Real.cosh x)) ∧
      ∀ x, ellS 1 (1/2) b z (U 1) x = 2 * b / Real.cosh x - z ∧
        ellS 1 (1/2) b z (V 1) x = -(2 * b / Real.cosh x) - z := by
  have hL := isLen_half
  have hd : (row (1/2) 1).d = 0 := (hL.last 1 rfl).2
  have mU : (U 1).mem ((1:ℕ):ℕ∞) := ⟨le_rfl, le_rfl⟩
  have mV : (V 1).mem ((1:ℕ):ℕ∞) := ⟨le_rfl, rfl⟩
  have aU : ∀ x, (U 1).a (1/2) x = 1 / (2 * π * Real.cosh x) := fun x => by
    rw [a_eq]
    have e1 : (U 1).wid (1/2) = 1/2 := by
      change (1 - 1/2 : ℝ) = 1/2
      norm_num
    have e2 : (U 1).sg (1/2) = 1 := rfl
    rw [e1, e2]
    unfold KK
    rw [show π * (1/2) = π/2 by ring, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  have aV : ∀ x, (V 1).a (1/2) x = - (U 1).a (1/2) x := a_minus hd
  have sU : (U 1).sg (1/2) = 1 := rfl
  have sV : (V 1).sg (1/2) = -1 := rfl
  have hc : ∀ (i j : Sp ((1:ℕ):ℕ∞)) (g : ℝ → ℝ) x, conv (B (1/2) i j) g x = 0 := fun i j g x => by
    have e : B (1/2) i j = fun _ => 0 := funext (B_half i j)
    rw [e]; exact conv_zero_left g x
  have hD : ∀ (i : Sp ((1:ℕ):ℕ∞)) x, i.1.a (1/2) x = i.1.sg (1/2) * TS (1/2) b z i x := fun i x => by
    have h1 := coupledD hL b z i x
    simp only [hc] at h1
    linarith [h1.unique hasSum_zero]
  have hE : ∀ (i : Sp ((1:ℕ):ℕ∞)) x, ellS ((1:ℕ):ℕ∞) (1/2) b z i x =
      ampl (1/2) b * i.1.a (1/2) x - z * i.1.len (1/2) := fun i x => by
    have h1 := coupledL hL b hz i x
    simp only [hc, mul_zero] at h1
    linarith [h1.unique hasSum_zero]
  have hA : ampl (1/2) b = 4 * π * b := by
    unfold ampl
    rw [show π * (1/2) = π/2 by ring, Real.sin_pi_div_two, mul_one]
  have hp := Real.pi_pos
  refine ⟨(hL.eq_len).symm, rfl, rfl, aV, B_half, fun x => ⟨?_, ?_⟩, fun x => ⟨?_, ?_⟩⟩
  · have h1 := hD ⟨U 1, mU⟩ x
    change (U 1).a (1/2) x = (U 1).sg (1/2) * TS (1/2) b z (U 1) x at h1
    rw [sU, one_mul] at h1
    rw [← h1, aU]
  · have h1 := hD ⟨V 1, mV⟩ x
    change (V 1).a (1/2) x = (V 1).sg (1/2) * TS (1/2) b z (V 1) x at h1
    rw [sV, aV, aU] at h1
    linarith
  · have h1 := hE ⟨U 1, mU⟩ x
    refine h1.trans ?_
    change ampl (1/2) b * (U 1).a (1/2) x - z * ((1:ℕ):ℝ) = _
    rw [hA, aU]
    have := Real.cosh_pos x
    push_cast
    field_simp
    ring
  · have h1 := hE ⟨V 1, mV⟩ x
    refine h1.trans ?_
    change ampl (1/2) b * (V 1).a (1/2) x - z * ((1:ℕ):ℝ) = _
    rw [hA, aV, aU]
    have := Real.cosh_pos x
    push_cast
    field_simp
    ring

#print axioms example_half
end XXZ.AnnalsGibbs.TBA.Plane
end
