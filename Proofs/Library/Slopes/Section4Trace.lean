import StringsIX.RatDifferentTrace
import AnnalsGibbs.ClaudeTBATail

/-! The finite-column vacuum factor in Section 4.2 and the reference
solution of Section 4.1 use the same field, including z = 0. -/

namespace XXZ.ANU.Section4

open MeasureTheory XXZ.AnnalsGibbs XXZ.AnnalsGibbs.TBA

/-- The physical trace of a dimension-D column is χ_D(z). -/
theorem column_trace_eq_chi (z : ℝ) (D : ℕ) :
    Distinct.trace z D = TBA.chi z D := by
  by_cases hz : z = 0
  · subst z
    simp [Distinct.trace, chi_zero_field]
  rw [TBA.chi, ite_eq_right hz, eq_div_iff (sinh_half_ne hz), mul_div_assoc]
  exact Distinct.trace_sinh z D

/-- The column trace fixes both the potential and the particle density
on every positive row. The filling in the linear equation is H/T. -/
theorem equilibrium_row_zero {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    (M : Model X μ) (z : ℝ) {j : ℕ} (hj : 1 ≤ j) (x : X) :
    M.l z 0 j x = Real.log (Distinct.trace z j * Distinct.trace z (j+2)) ∧
    M.T z 0 j x - M.H z 0 j x = M.T z 0 j x / Distinct.trace z (j+1) ^ 2 := by
  have hl : M.l z 0 j x = lref z j := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
    exact M.l_zero z n x
  simp only [column_trace_eq_chi, Model.H, Model.q, hl, fill_lref z hj]
  exact ⟨rfl, by rw [div_eq_mul_inv]; ring⟩

#print axioms column_trace_eq_chi
#print axioms equilibrium_row_zero

end XXZ.ANU.Section4
