import XXZ.PhaseThreeLocalChain
import XXZ.Step37Degree

/-! Step 61, fixed angle, §5. Fix one integer input per eigenline with a
nonzero component on that line. First use the eigenvectors as test rows,
giving a diagonal matrix. Multilinearity then selects ordinary word rows.
A second multilinear expansion shows that integral exterior coordinates
suffice for integral observation determinants. -/

noncomputable section
open Matrix Finset
namespace XXZ.Step61.Fixed
open Step37

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Expand a determinant whose i-th row is a weighted sum of rows. -/
theorem det_rows_sum (a : ι → ι → ℝ) (r : ι → ι → ι → ℝ) :
    (Matrix.of fun i j => ∑ s, a i s * r i s j).det =
      ∑ f : ι → ι, (∏ i, a i (f i)) * (Matrix.of fun i j => r i (f i) j).det := by
  let g : ι → ι → (ι → ℝ) := fun i s => a i s • r i s
  have h : (Matrix.of fun i j => ∑ s, a i s * r i s j) =
      Matrix.of (fun i => ∑ s, g i s) := by
    ext i j
    simp [g]
  rw [h]
  have he := (Matrix.detRowAlternating (n := ι) (R := ℝ)).toMultilinearMap.map_sum
    (α := fun _ => ι) g
  refine he.trans ?_
  refine sum_congr rfl fun f _ => ?_
  exact Matrix.det_mul_column (fun i => a i (f i)) (Matrix.of fun i j => r i (f i) j)

def observation (U : Matrix ι ι ℝ) (f : ι → ι) (z : ι → ι → ℤ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => U (f i) j * (Uᵀ *ᵥ realVector (z i)) j

/-- Using the i-th eigenvector as the test row at i gives a nonzero
diagonal determinant. Hence some choice of word rows also works. -/
theorem exists_word_rows (U : Matrix ι ι ℝ) (hU : Uᵀ * U = 1)
    (z : ι → ι → ℤ) (hz : ∀ i, (Uᵀ *ᵥ realVector (z i)) i ≠ 0) :
    ∃ f : ι → ι, (observation U f z).det ≠ 0 := by
  let r : ι → ι → ι → ℝ := fun i s j => U s j * (Uᵀ *ᵥ realVector (z i)) j
  have h : (Matrix.of fun i j => ∑ s, Uᵀ i s * r i s j) =
      diagonal (fun i => (Uᵀ *ᵥ realVector (z i)) i) := by
    ext i j
    simp only [Matrix.of_apply, r, ← mul_assoc, ← sum_mul, ← Matrix.mul_apply, hU]
    by_cases he : i = j
    · subst j; simp
    · simp [he]
  have hne : (∑ f : ι → ι, (∏ i, Uᵀ i (f i)) * (observation U f z).det) ≠ 0 := by
    change (∑ f : ι → ι,
      (∏ i, Uᵀ i (f i)) * (Matrix.of fun i j => r i (f i) j).det) ≠ 0
    rw [← det_rows_sum (fun i s => Uᵀ i s) r, h, det_diagonal]
    exact prod_ne_zero_iff.mpr fun i _ => hz i
  obtain ⟨f, _, hf⟩ := exists_ne_zero_of_sum_ne_zero hne
  exact ⟨f, right_ne_zero_of_mul hf⟩

/-- Integrality of all coordinates of the exterior product at X=1.
The individual basis matrices do not have to be integral. -/
def IntegralMinors (A : ι → Matrix ι ι ℝ) : Prop :=
  ∀ f g : ι → ι, ∃ z : ℤ, (Matrix.of fun i j => A j (f i) (g i)).det = (z : ℝ)

theorem IntegralMinors.evaluate {A : ι → Matrix ι ι ℝ} (ha : IntegralMinors A)
    (f : ι → ι) (z : ι → ι → ℤ) :
    ∃ w : ℤ, (Matrix.of fun i j => ∑ s, A j (f i) s * realVector (z i) s).det = (w : ℝ) := by
  choose w hw using ha f
  refine ⟨∑ g : ι → ι, (∏ i, z i (g i)) * w g, ?_⟩
  have he := det_rows_sum (fun i => realVector (z i)) (fun i s j => A j (f i) s)
  simp only [mul_comm (realVector _ _)] at he
  rw [he]
  push_cast
  refine sum_congr rfl fun g _ => ?_
  rw [hw g]
  rfl

/-- The primitive exterior product with squared norm cP gives the
nonzero-integer lower bound in §5, including the normalization. -/
theorem integer_lower {A : ι → Matrix ι ι ℝ} (ha : IntegralMinors A)
    (U : Matrix ι ι ℝ) (hU : Uᵀ * U = 1) (β : ι → ι → ℝ)
    (hA : ∀ j, A j = U * diagonal (β j) * Uᵀ)
    (f : ι → ι) (z : ι → ι → ℤ) (hne : (observation U f z).det ≠ 0)
    (hpos : 0 < traceGram A) :
    1 ≤ (observation U f z).det ^ 2 * traceGram A := by
  have hG := deg_traceGram_frame A U β hU hA
  obtain ⟨w, hw⟩ := ha.evaluate f z
  rw [deg_obs_frame A U β hA (fun i => realVector (z i)) f] at hw
  change (observation U f z).det * (Matrix.of β).det = (w : ℝ) at hw
  rw [hG, ← mul_pow, hw]
  rw [hG] at hpos
  have hw0 : w ≠ 0 := by
    intro h
    have hd : (Matrix.of β).det ≠ 0 := by
      intro hd
      rw [hd] at hpos
      norm_num at hpos
    have h' := mul_ne_zero hne hd
    exact h' (by rw [hw, h, Int.cast_zero])
  have hi : (1 : ℤ) ≤ w ^ 2 := by
    have : (0 : ℤ) < w ^ 2 := sq_pos_of_ne_zero hw0
    omega
  exact_mod_cast hi

end XXZ.Step61.Fixed
