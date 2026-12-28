import XXZ.PhaseThreeLocalPowers
import XXZ.PhaseThreeDominated

/-! Exponential trace bounds control the dimension of the subspace
above the two thresholds of step 61, (4). -/
noncomputable section
open Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator
namespace XXZ.Step61.Fixed
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem exp_entries (d : ι → ℝ) (i : ι) : exp d i = Real.exp (d i) := by
  have e := (exp_series_hasSum_exp' (𝕂:=ℝ) d).map (Pi.evalAddMonoidHom _ i) (continuous_apply i)
  have f := (exp_series_hasSum_exp' (𝕂:=ℝ) (d i))
  rw [Real.exp_eq_exp_ℝ]
  exact e.unique f

theorem trace_exp_smul {A : Matrix ι ι ℝ} (ha : A.IsHermitian) (c : ℝ) :
    trace (exp (c • A)) = ∑ i, Real.exp (c * ha.eigenvalues i) := by
  let u := Unitary.toUnits ha.eigenvectorUnitary
  have h : A = (u : Matrix ι ι ℝ) * diagonal ha.eigenvalues * (↑u⁻¹ : Matrix ι ι ℝ) := by
    exact ha.spectral_theorem
  conv_lhs => rw [h,← smul_mul_assoc]
  rw [← mul_smul_comm,← diagonal_smul,Matrix.exp_units_conj,Matrix.trace_units_conj,
    Matrix.exp_diagonal,trace_diagonal]
  exact sum_congr rfl (fun i _ => exp_entries _ _)

theorem two_tail_le {A : Matrix ι ι ℝ} (ha : A.IsHermitian) (c : ℝ) (hc : 0 ≤ c) :
    (Fintype.card {i // 1 < |ha.eigenvalues i|} : ℝ) ≤
      Real.exp (-c) * (trace (exp (c • A)) + trace (exp ((-c) • A))) := by
  classical
  rw [trace_exp_smul ha,trace_exp_smul ha,← sum_add_distrib,Finset.mul_sum]
  rw [Fintype.card_subtype]
  have he : ((univ.filter fun i => 1 < |ha.eigenvalues i|).card : ℝ) =
      ∑ i, if 1 < |ha.eigenvalues i| then (1:ℝ) else 0 := by
    rw [← sum_filter]; simp
  rw [he]
  apply sum_le_sum
  intro i _
  rw [mul_add,← Real.exp_add,← Real.exp_add]
  split
  next hx =>
    rcases lt_abs.mp hx with h|h
    · exact le_add_of_le_of_nonneg (Real.one_le_exp (by nlinarith)) (Real.exp_pos _).le
    · exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.one_le_exp (by nlinarith))
  · positivity

end XXZ.Step61.Fixed
