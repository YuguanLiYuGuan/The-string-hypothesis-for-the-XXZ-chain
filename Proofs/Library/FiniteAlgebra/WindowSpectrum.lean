import XXZ.PhaseThreeWindowWalls
import XXZ.PhaseThreeWindowHopping
import XXZ.PhaseThreeWedgeLimit

/-! Step 61. The spectral moments in step61_lead.md (4) hold for every
real anisotropy and every orthonormal eigenbasis. At the fixed angle
they remove the low-energy count from the inputs to §5. -/

noncomputable section
open Matrix Finset Real Filter
namespace XXZ.Step61.Fixed
open Step33 Step34 Step37

variable {n : ℕ}

private lemma wall_count_sum (n : ℕ) :
    ∑ s : Word n, (domainWallCount s : ℝ) = dimR n * n := by
  have h := XXZ.sum_domainWallCount_halfFilling n
  rw [XXZ.sector_card] at h
  unfold dimR
  exact_mod_cast h

theorem spectrum_first_moment (Δ : ℝ) (U : Mat n) (hU : Uᵀ * U = 1)
    (E : Word n → ℝ) (he : ∀ j, (hopping n + Δ • W n) *ᵥ Uᵀ j = E j • Uᵀ j) :
    ∑ j, E j = Δ * n * dimR n := by
  let H := hopping n + Δ • W n
  have he' : H * U = U * diagonal E := by
    ext i j
    rw [mul_diagonal, mul_comm (U i j) (E j)]
    exact congrFun (he j) i
  have ht : trace H = Δ * n * dimR n := by
    have hh (s : Word n) : hopping n s s = 0 := by
      rw [hopping_eq_hopQ, wal_hopQ_diag]; norm_num
    simp only [trace, H, diag_apply, Matrix.add_apply, hh, zero_add, Matrix.smul_apply,
      smul_eq_mul, W, diagonal_apply_eq, ← mul_sum, wall_count_sum]
    ring
  have hu : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have h := Matrix.trace_mul_cycle' H U Uᵀ
  rw [hu, Matrix.mul_one, he', ← Matrix.mul_assoc, hU, Matrix.one_mul, trace_diagonal] at h
  exact h.symm.trans ht

private lemma spectral_sq (A U : Mat n) (hU : Uᵀ * U = 1)
    (E : Word n → ℝ) (he : ∀ j, A *ᵥ Uᵀ j = E j • Uᵀ j) :
    ∑ j, E j ^ 2 = ∑ s, ∑ t, (A s t)^2 := by
  have hu : (Uᵀ)ᵀ * Uᵀ = 1 := by rw [transpose_transpose]; exact mul_eq_one_comm.mp hU
  have hcol (j : Word n) : ∑ s, (U s j)^2 = 1 := by
    simpa only [Matrix.mul_apply, transpose_apply, one_apply_eq, sq] using
      congrArg (fun M : Mat n => M j j) hU
  have hm (s j : Word n) : coefficient Uᵀ (A s) j = E j * U s j := by
    rw [show coefficient Uᵀ (A s) j = (A *ᵥ Uᵀ j) s by
      simp only [coefficient, Matrix.mulVec, dotProduct, mul_comm], he]
    rfl
  calc
    _ = ∑ j, ∑ s, (coefficient Uᵀ (A s) j)^2 := by
      simp only [hm, mul_pow, ← mul_sum, hcol, mul_one]
    _ = _ := by
      rw [Finset.sum_comm]
      exact sum_congr rfl fun s _ => coefficient_sq Uᵀ hu (A s)

/-- The exact second centered moment, with the denominator cleared.
The eigenvalues are counted with multiplicity. -/
theorem spectrum_second_moment (hn : 2 ≤ n) (Δ : ℝ) (U : Mat n) (hU : Uᵀ * U = 1)
    (E : Word n → ℝ) (he : ∀ j, (hopping n + Δ • W n) *ᵥ Uᵀ j = E j • Uᵀ j) :
    (2 * (n : ℝ) - 1) * ∑ j, (E j - Δ * n)^2 =
      ((2 * (n : ℝ) - 1) * n + Δ^2 * n * ((n : ℝ) - 1)) * dimR n := by
  let A := hopping n + Δ • W n - (Δ * n) • (1 : Mat n)
  have hA (j : Word n) : A *ᵥ Uᵀ j = (E j - Δ * n) • Uᵀ j := by
    unfold A
    rw [sub_mulVec, he j, smul_mulVec, one_mulVec, sub_smul]
  rw [spectral_sq A U hU _ hA]
  simp only [A, hamiltonian_row_sq, sum_add_distrib, ← mul_sum, wall_count_sum]
  linear_combination Δ^2 * walls_second_moment hn

variable {k : ℕ} {P : ℝ}

/-- Removing the low-energy columns costs at most 1125000 D/n columns. -/
theorem WedgeData.low_card (a : WedgeData n k P) (hn : 2 ≤ n) :
    (a.highᶜ.card : ℝ) * n ≤ 1125000 * dimR n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hd : 0 ≤ dimR n := by unfold dimR; positivity
  have hv : ∑ j, (a.E j - (1 / 2 : ℝ) * n)^2 ≤ (9 / 8 : ℝ) * n * dimR n := by
    apply le_of_mul_le_mul_left _ (show 0 < 2 * (n:ℝ) - 1 by linarith)
    rw [spectrum_second_moment hn _ _ a.orthogonal _ a.eigen]
    linarith only [mul_nonneg hn0.le hd]
  have hsmall (j : Word n) (hj : j ∈ a.highᶜ) :
      (0.001 * (n:ℝ))^2 ≤ (a.E j - (1 / 2 : ℝ) * n)^2 := by
    have hj' : |a.E j| < 0.499 * n := by
      simpa [WedgeData.high] using hj
    rw [← neg_sq (a.E j - (1 / 2 : ℝ) * n)]
    exact pow_le_pow_left₀ (by positivity) (by linarith [le_abs_self (a.E j)]) _
  have h := (sum_le_sum hsmall).trans ((sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans hv)
  rw [sum_const, nsmul_eq_mul] at h
  apply le_of_mul_le_mul_right _ hn0
  linarith only [h]

theorem WedgeBounds.of_rank {p : ℕ → ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∃ (k : ℕ) (a : WedgeData n k (p n)),
      (1 - δ) * dimR n ≤ (k : ℝ) ∧ log a.c ≤ δ * dimR n * n ^ 2) :
    WedgeBounds p := by
  intro δ hδ
  filter_upwards [h δ hδ, eventually_ge_atTop 2,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (1125000 / δ))] with n ha hn hn'
  obtain ⟨k, a, hk, hc⟩ := ha
  refine ⟨k, a, hk, ?_, hc⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 ≤ dimR n := by unfold dimR; positivity
  apply le_of_mul_le_mul_right _ hn0
  exact (a.low_card hn).trans (by
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hn') hd])

end XXZ.Step61.Fixed
