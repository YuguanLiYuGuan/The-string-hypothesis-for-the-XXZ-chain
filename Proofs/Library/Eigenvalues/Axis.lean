import Mathlib
import XXZ.Step36Link
import XXZ.Step36Count
import XXZ.Step36Frame
import XXZ.Step36Cross

/-! Step 36. The axis data of the open chain, and the weighted rate from `SlaterData` alone.

`axisData n` constructs `AxisData n` with no hypothesis:

* the frame and the free slopes come from `Pencil.exists_frame` at `z = 0`;
* the inequality `cross` is `Pencil.crossing_count` for the physical pencil, with the slope count
  of Theorem A (`axis_slope_count`) as the bound `T = weightedTotal n`.

The physical pencil `Kc n + z • Bc n` uses the wall matrix minus `(2n-1)/2`, so levels and
slopes are shifted by this constant when passing to `hopping n + z • W n`.

`weighted_rate_of_slater` is then the conclusion of `Step34.weighted_rate`, word for word, with
`SlaterData (hopping n)` as the only hypothesis. -/
noncomputable section
open Polynomial Finset Filter Topology
namespace XXZ.Step36
open Step33 Step34 Step22 Pencil

variable {n : ℕ}

/-- The wall matrix is the shifted wall matrix plus a scalar. -/
theorem W_eq_shift (n : ℕ) :
    W n = Bshift n + (((2*n-1 : ℕ) : ℝ)/2) • (1 : Matrix (Word n) (Word n) ℝ) := by
  ext i j
  simp only [W, Bshift, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
    Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The eigenvalues of the shifted wall matrix. -/
theorem Bc_charpoly (n : ℕ) :
    (Bc n).charpoly =
      ∏ w : Word n, (X - C (((domainWallCount w : ℝ) - ((2*n-1 : ℕ) : ℝ)/2 : ℝ) : ℂ)) := by
  unfold Bc Bshift
  rw [Matrix.charpoly_map, Matrix.charpoly_diagonal, Polynomial.map_prod]
  refine prod_congr rfl fun w _ => ?_
  simp

/-- **The axis data exist.** -/
theorem axisData (n : ℕ) : Nonempty (AxisData n) := by
  classical
  obtain ⟨μ₀, hμ₀⟩ := axis_family n 0
  obtain ⟨π, V, hVV, hKV, hblock⟩ :=
    exists_frame (A := hopping n) (B := Bshift n) (hopping_hermitian n)
      (Matrix.isHermitian_diagonal _) hμ₀
  obtain ⟨ω, hω⟩ : ∃ ω : Word n → ℝ → ℝ, RealFamily (Bc n) (Kc n) 0 ω :=
    exists_realFamily (Matrix.isHermitian_diagonal _) (hopping_hermitian n) 0
  refine ⟨{
    energy := fun i => μ₀ (π i) 0
    free := fun i => deriv (μ₀ (π i)) 0 + ((2*n-1 : ℕ) : ℝ)/2
    frame := V
    ortho := hVV
    eigen := hKV
    block := ?_
    exceptional := univ.image fun w : Word n => (domainWallCount w : ℝ)
    cross := ?_ }⟩
  · intro i j hij
    rw [W_eq_shift, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, hblock i j hij,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVV, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  · intro s hs
    set h : ℝ := ((2*n-1 : ℕ) : ℝ)/2 with hh
    -- the level is not an eigenvalue of the shifted wall matrix
    have hroot : ¬ (Bc n).charpoly.IsRoot ((s - h : ℝ) : ℂ) := by
      rw [IsRoot.def, Bc_charpoly, eval_prod, Finset.prod_eq_zero_iff]
      rintro ⟨w, -, hw⟩
      apply hs
      rw [mem_image]
      refine ⟨w, mem_univ _, ?_⟩
      rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hw
      have hw' := Complex.ofReal_injective hw
      linarith
    -- the eigenvalues of the wall matrix, as values of the family at infinity
    have hω0 : ∏ i, (X - C ((ω i 0 : ℝ) : ℂ)) =
        ∏ w : Word n, (X - C (((domainWallCount w : ℝ) - h : ℝ) : ℂ)) := by
      rw [← charpoly_at_infinity hω, Bc_charpoly]
    obtain ⟨ρ, hρ⟩ := exists_perm_of_prod_eq
      (f := fun i => ((ω i 0 : ℝ) : ℂ))
      (g := fun w : Word n => (((domainWallCount w : ℝ) - h : ℝ) : ℂ)) hω0
    have hρ' : ∀ i, ω i 0 = (domainWallCount (ρ i) : ℝ) - h := fun i =>
      Complex.ofReal_injective (hρ i)
    have hne : ∀ i, ω i 0 ≠ s - h := by
      intro i hi
      apply hs
      rw [mem_image]
      exact ⟨ρ i, mem_univ _, by linarith [hρ' i]⟩
    have hcount := crossing_count (fun t => axis_family n t) hω hμ₀ (s - h) hne (weightedTotal n)
      (fun S E hE => axis_slope_count n (s - h) hroot S (fun _ => E) hE)
    -- back to walls and free slopes
    have e1 : (univ.filter fun i => s - h < ω i 0).card =
        (univ.filter fun w : Word n => s < (domainWallCount w : ℝ)).card := by
      rw [← card_filter_perm ρ (fun w => s < (domainWallCount w : ℝ))]
      refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
      rw [hρ' i]
      constructor <;> intro h' <;> linarith
    have e2 : (univ.filter fun i => s - h ≤ deriv (μ₀ i) 0).card =
        (univ.filter fun i => s ≤ deriv (μ₀ (π i)) 0 + h).card := by
      rw [← card_filter_perm π (fun k => s - h ≤ deriv (μ₀ k) 0)]
      refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
      constructor <;> intro h' <;> linarith
    rw [e1, e2] at hcount
    rw [Finset.sum_boole, Finset.sum_boole]
    exact_mod_cast hcount

/-- The conclusion of `Step34.weighted_rate`, word for word, from `SlaterData` alone. -/
theorem weighted_rate_of_slater (n : ℕ) (hn : 1 ≤ n) (h : SlaterData (hopping n)) :
    dimR n * (1 - 144 / lengthR n ^ (1/3:ℝ)) ≤ weightedTotal n :=
  weighted_rate n hn h (axisData n)

/-- The asymptotic form, from `SlaterData` alone. -/
theorem weighted_eventually_of_slater (h : ∀ᶠ n in atTop, SlaterData (hopping n))
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ n in atTop, dimR n * (1-ε) ≤ weightedTotal n :=
  weighted_eventually (h.mono fun n hn => ⟨hn, axisData n⟩) he

end XXZ.Step36
