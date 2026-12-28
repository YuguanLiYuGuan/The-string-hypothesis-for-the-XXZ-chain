import StringsIX.CumulIXPressure

/-! In a column with n thermal pairs any subset of k displacements
gives the same logarithmic coefficient as the full set of a column
with k pairs. In particular one column determines every pressure
coefficient through its own order. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n R : ℕ}
open Bethe Gibbs Matrix
variable {W : Q.Weights} {Δ : ℝ}

def transfer (W : Q.Weights) (z : ℝ) (b : Variables n) :=
  ((gFactor W 2 0)⁻¹ ^ n) • columnMatrix W z 1 0 b

theorem matrix_eigen (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) (n : ℕ) :
    ∀ᶠ b : Variables n in 𝓝 0, ∃ v : Singlet.State n → ℂ, v ≠ 0 ∧
      transfer W z b *ᵥ v = leading hW hw z n b • v := by
  let A := thermal hW hw z n
  filter_upwards [A.line,A.eigen hW hw] with b hb hb'
  refine ⟨A.w b,?_,?_⟩
  · intro hv
    have hi : A.w b A.x = 1 := hb.normalized
    rw [hv,Pi.zero_apply] at hi
    exact zero_ne_one hi
  rw [transfer,Matrix.smul_mulVec,apply_operator,hb' 1 0,smul_smul]
  rfl

theorem matrix_trace (W : Q.Weights) (z : ℝ) (b : Variables n) (L : ℕ) :
    Matrix.trace (transfer W z b ^ L) = basicPartition L W z b := by
  rw [transfer,smul_pow,Matrix.trace_smul,smul_eq_mul,basic_exchange]

theorem trace_subset (hW : Physical W) (hw : W.s W.η ≠ 0)
    (z : ℝ) (hR : n < R) (S : Finset (Fin n)) :
    Jets.mixed direction S (fun b => log (Matrix.trace (transfer W z b ^ R))) 0 =
      (R:ℂ) * Jets.mixed direction S (fun b => log (leading hW hw z n b)) 0 := by
  simp only [matrix_trace]
  exact exact_log hW hw z hR S

theorem finite_subset (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (z : ℝ) (hR : 2 ≤ R) (hn : n < R) (S : Finset (Fin n)) :
    iteratedDeriv S.card (finite z Δ R) 0 =
      Jets.mixed direction S (fun b => log (leading hW hw z n b)) 0 := by
  rw [← normalized_log hW hw hΔ z hR,iteratedDeriv_div_const,
    exact_axis hW hw z hn S,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]

theorem subset_coefficient (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (z : ℝ) (S : Finset (Fin n)) :
    Jets.mixed direction S (fun b => log (leading hW hw z n b)) 0 =
      coefficient hW hw z S.card := by
  have hs : S.card ≤ n := by simpa using card_le_univ S
  have hl : 2 ≤ n+2 := by omega
  exact (finite_subset hW hw hΔ z hl (by omega) S).symm.trans
    (periodic_exact hW hw hΔ z hl (by omega))

theorem subset_exact (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (z : ℝ) (S : Finset (Fin n)) (hR : 2 ≤ R) (hs : S.card < R) :
    Jets.mixed direction S (fun b => log (leading hW hw z n b)) 0 =
      iteratedDeriv S.card (finite z Δ R) 0 :=
  (subset_coefficient hW hw hΔ z S).trans (periodic_exact hW hw hΔ z hR hs).symm

theorem subset_pressure (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (z : ℝ) (h : UniformRemainder (echo W z))
    (S : Finset (Fin n)) :
    Jets.mixed direction S (fun b => log (leading hW hw z n b)) 0 =
      iteratedDeriv S.card (p z Δ) 0 + (if S.card = 1 then (Δ:ℂ) else 0) :=
  (subset_coefficient hW hw hΔ z S).trans (pressure_deriv hW hw hΔ z h S.card).symm

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.matrix_eigen
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.matrix_trace
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.trace_subset
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.finite_subset
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.subset_coefficient
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.subset_exact
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.subset_pressure
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
end
