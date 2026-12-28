import XXZ.PhaseThreeUniformInput
import XXZ.PhaseThreeWindowSpectrum

/-! The variance on the full space, after dividing the Hamiltonian
by X. This is the uniform version of WedgeData.low_card. -/

noncomputable section
open Matrix Finset Filter Real
namespace XXZ.Step61.Fixed
open Step33 Step34 Step37

variable {n : ℕ}

theorem high_columns (hn : 2 ≤ n) (x : ℝ) (hx : 1 ≤ |x|) (U : Mat n) (E : Word n → ℝ)
    (hU : Uᵀ * U = 1) (hE : ∀ j, (hopping n + (x/2) • W n) *ᵥ Uᵀ j = E j • Uᵀ j) :
    ∃ H : Finset (Word n), (Hᶜ.card : ℝ) * n ≤ 1125000 * dimR n ∧
      ∀ v, UniformInput v → ∀ j ∈ H,
        |(Uᵀ *ᵥ v) j| ≤ exp (-γ * n ^ 2 + 4 * n) := by
  let H := univ.filter (fun j => 0.499 * n ≤ |E j / x|)
  refine ⟨H,?_,?_⟩
  · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hd : 0 ≤ dimR n := by unfold dimR; positivity
    have hx0 := abs_pos.mp (zero_lt_one.trans_le hx)
    have hx2 : 1 ≤ x^2 := by simpa using pow_le_pow_left₀ zero_le_one hx 2
    have hv : ∑ j, (E j / x - (1 / 2 : ℝ) * n)^2 ≤ (9 / 8 : ℝ) * n * dimR n := by
      have eq (j) : (E j / x - (1 / 2 : ℝ) * n)^2 = (E j - x/2 * n)^2 / x^2 := by
        field_simp
      simp_rw [eq,← Finset.sum_div]
      rw [div_le_iff₀ (sq_pos_of_ne_zero hx0)]
      apply le_of_mul_le_mul_left _ (show 0 < 2 * (n:ℝ) - 1 by linarith)
      rw [spectrum_second_moment hn _ U hU _ hE]
      have h₁ := mul_nonneg (mul_nonneg (mul_nonneg
        (show 0 ≤ 2*(n:ℝ)-1 by linarith) hn0.le) hd) (sub_nonneg.mpr hx2)
      have h₂ := mul_nonneg (mul_nonneg hn0.le hd) (sq_nonneg x)
      linarith only [h₁,h₂]
    have hsmall (j : Word n) (hj : j ∈ Hᶜ) :
        (0.001 * (n:ℝ))^2 ≤ (E j / x - (1 / 2 : ℝ) * n)^2 := by
      have hj' : |E j / x| < 0.499 * n := by simpa [H] using hj
      rw [← neg_sq (E j / x - (1 / 2 : ℝ) * n)]
      exact pow_le_pow_left₀ (by positivity) (by linarith [le_abs_self (E j / x)]) _
    have h := (sum_le_sum hsmall).trans ((sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans hv)
    rw [sum_const, nsmul_eq_mul] at h
    apply le_of_mul_le_mul_right _ hn0
    linarith only [h]
  · intro v hv j hj
    refine hv.2 x hx _ _ (mem_filter.mp hj).2 ?_ (hE j)
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using
      (congrArg (fun M : Mat n => M j j) hU).le

end XXZ.Step61.Fixed
