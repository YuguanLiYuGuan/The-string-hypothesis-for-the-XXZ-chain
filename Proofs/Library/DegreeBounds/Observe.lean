import Mathlib
import XXZ.Step37Defs
import XXZ.Step37Joint

/-! Step 37. Independent observations on a commuting family of real symmetric matrices.

`B0` is a family of `D = card ι` commuting real symmetric matrices with nonzero trace Gram
determinant, so that the family spans the full diagonal algebra of an orthonormal frame `U`
(`Step37Joint`). The columns of the orthogonal matrix `Φ` are eigenvectors of `T0`, which
commutes with the family, and equal eigenvalues occur only inside a group. The vectors `e q` are
supported on indices of depth `d ≤ a q`, and the matrix of their coordinates in the frame `Φ`,
truncated to the group of `q`, is nonsingular.

* `exists_observation`: there are `D` observations (a row `τ i` and a test vector `y i`) which are
  independent on the family, of total depth at most `∑ a`.

Auxiliary statements, all with the prefix `obs_`:

* `obs_trace_mul`: the trace form in a joint frame.
* `obs_det_frame_ne_zero`: the matrix of joint eigenvalues is nonsingular.
* `obs_separate`: two different frame vectors are separated by a member of the family.
* `obs_commutant_diagonal`: a matrix commuting with the family is diagonal in the frame.
* `obs_eigenvalue_eq`: the eigenvalue of a column of `Φ` that overlaps a frame vector.
* `obs_truncation`: the truncation to the groups is invisible after the change of frame.
* `obs_exists_perm`: a nonzero determinant has a nonzero term in the Leibniz formula.
* `obs_det_ne_zero`: the determinant of the observations. -/
noncomputable section
open Finset Real Polynomial
namespace XXZ.Step37

section observe
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The trace form on two matrices that are diagonal in the same orthonormal frame. -/
theorem obs_trace_mul (U : Matrix ι ι ℝ) (hU : U.transpose * U = 1) (b c : ι → ℝ) :
    ((U * Matrix.diagonal b * U.transpose) * (U * Matrix.diagonal c * U.transpose)).trace
      = ∑ l, b l * c l := by
  have h : (U * Matrix.diagonal b * U.transpose) * (U * Matrix.diagonal c * U.transpose)
      = U * (Matrix.diagonal (fun l => b l * c l) * U.transpose) := by
    calc (U * Matrix.diagonal b * U.transpose) * (U * Matrix.diagonal c * U.transpose)
        = U * (Matrix.diagonal b * ((U.transpose * U) * (Matrix.diagonal c * U.transpose))) := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun l => b l * c l) * U.transpose) := by
          rw [hU, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal b),
            Matrix.diagonal_mul_diagonal]
  rw [h, Matrix.trace_mul_comm, Matrix.mul_assoc, hU, Matrix.mul_one, Matrix.trace_diagonal]

/-- If the trace Gram determinant of a family that is diagonal in a joint orthonormal frame does
not vanish, then the matrix of the joint eigenvalues is nonsingular. -/
theorem obs_det_frame_ne_zero (B0 : ι → Matrix ι ι ℝ) (U : Matrix ι ι ℝ) (β : ι → ι → ℝ)
    (hU : U.transpose * U = 1) (hB : ∀ j, B0 j = U * Matrix.diagonal (β j) * U.transpose)
    (gram : traceGram B0 ≠ 0) : (Matrix.of fun i l => β i l : Matrix ι ι ℝ).det ≠ 0 := by
  intro h0
  apply gram
  have hG : (Matrix.of fun i j => (B0 i * B0 j).trace : Matrix ι ι ℝ)
      = (Matrix.of fun i l => β i l : Matrix ι ι ℝ)
        * (Matrix.of fun i l => β i l : Matrix ι ι ℝ).transpose := by
    ext i j
    rw [Matrix.of_apply, hB i, hB j, obs_trace_mul U hU, Matrix.mul_apply]
    rfl
  unfold traceGram
  rw [hG, Matrix.det_mul, h0, zero_mul]

/-- Two different vectors of the frame are separated by some member of the family. -/
theorem obs_separate (β : ι → ι → ℝ) (hW : (Matrix.of fun i l => β i l : Matrix ι ι ℝ).det ≠ 0)
    {l l' : ι} (hll : l ≠ l') : ∃ j, β j l ≠ β j l' := by
  by_contra hcon
  have hall : ∀ j, β j l = β j l' := fun j => by
    by_contra hj
    exact hcon ⟨j, hj⟩
  exact hW (Matrix.det_zero_of_column_eq hll hall)

/-- A matrix that commutes with every member of a family whose joint eigenvalues separate the
vectors of the joint orthonormal frame `U` is diagonal in that frame. -/
theorem obs_commutant_diagonal (B0 : ι → Matrix ι ι ℝ) (sym : ∀ j, (B0 j).transpose = B0 j)
    (U : Matrix ι ι ℝ) (β : ι → ι → ℝ) (hU' : U * U.transpose = 1)
    (hBU : ∀ j, B0 j * U = U * Matrix.diagonal (β j))
    (hsep : ∀ l l', l ≠ l' → ∃ j, β j l ≠ β j l')
    (T0 : Matrix ι ι ℝ) (hT : ∀ j, T0 * B0 j = B0 j * T0) :
    ∃ θ : ι → ℝ, T0 * U = U * Matrix.diagonal θ := by
  have hUB : ∀ j, U.transpose * B0 j = Matrix.diagonal (β j) * U.transpose := by
    intro j
    have h := congrArg Matrix.transpose (hBU j)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, sym j, Matrix.diagonal_transpose] at h
    exact h
  have hcomm : ∀ j, (U.transpose * T0 * U) * Matrix.diagonal (β j)
      = Matrix.diagonal (β j) * (U.transpose * T0 * U) := by
    intro j
    calc (U.transpose * T0 * U) * Matrix.diagonal (β j)
        = U.transpose * T0 * (U * Matrix.diagonal (β j)) := by rw [Matrix.mul_assoc]
      _ = U.transpose * (T0 * B0 j) * U := by
          rw [← hBU j]
          simp only [Matrix.mul_assoc]
      _ = (U.transpose * B0 j) * (T0 * U) := by
          rw [hT j]
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (β j) * (U.transpose * T0 * U) := by
          rw [hUB j]
          simp only [Matrix.mul_assoc]
  have hoff : ∀ l l', l ≠ l' → (U.transpose * T0 * U) l l' = 0 := by
    intro l l' hll
    obtain ⟨j, hj⟩ := hsep l l' hll
    have h := congrFun (congrFun (hcomm j) l) l'
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    have h2 : (U.transpose * T0 * U) l l' * (β j l' - β j l) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · exact absurd (by linarith) hj
  have hTd : U.transpose * T0 * U = Matrix.diagonal fun l => (U.transpose * T0 * U) l l := by
    ext l l'
    by_cases hll : l = l'
    · subst hll
      rw [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ hll, hoff l l' hll]
  refine ⟨fun l => (U.transpose * T0 * U) l l, ?_⟩
  rw [← hTd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU', Matrix.one_mul]

/-- If the column `p` of the eigenframe `Φ` of `T0` overlaps the vector `l` of a frame `U` in
which `T0` is diagonal, then the two eigenvalues agree. -/
theorem obs_eigenvalue_eq (Φ T0 U : Matrix ι ι ℝ) (hΦ : Φ.transpose * Φ = 1)
    (hΦ' : Φ * Φ.transpose = 1) (lam θ : ι → ℝ) (hTΦ : T0 * Φ = Φ * Matrix.diagonal lam)
    (hTU : T0 * U = U * Matrix.diagonal θ) (p l : ι) (h : (Φ.transpose * U) p l ≠ 0) :
    lam p = θ l := by
  have h1 : Φ.transpose * T0 = Matrix.diagonal lam * Φ.transpose := by
    calc Φ.transpose * T0 = Φ.transpose * T0 * (Φ * Φ.transpose) := by rw [hΦ', Matrix.mul_one]
      _ = Φ.transpose * (T0 * Φ) * Φ.transpose := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam * Φ.transpose := by
          rw [hTΦ, ← Matrix.mul_assoc, hΦ, Matrix.one_mul]
  have h2 : Matrix.diagonal lam * (Φ.transpose * U)
      = (Φ.transpose * U) * Matrix.diagonal θ := by
    rw [← Matrix.mul_assoc, ← h1, Matrix.mul_assoc, hTU, Matrix.mul_assoc]
  have h3 := congrFun (congrFun h2 p) l
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h3
  have h4 : (lam p - θ l) * (Φ.transpose * U) p l = 0 := by linarith
  rcases mul_eq_zero.mp h4 with h5 | h5
  · linarith
  · exact absurd h5 h

/-- The truncation to the groups is invisible after the change of frame: a nonzero entry of
`(Φᵀ U)ᵀ Z`, where `Z` is the matrix of the coordinates of the vectors `e q` in the frame `Φ`
truncated to the groups, is the coordinate of `e q` along a vector of the frame `U`. -/
theorem obs_truncation {γ : Type*} [DecidableEq γ] (Φ U : Matrix ι ι ℝ)
    (hΦ' : Φ * Φ.transpose = 1) (lam θ : ι → ℝ)
    (hO : ∀ p l, (Φ.transpose * U) p l ≠ 0 → lam p = θ l)
    (g : ι → γ) (hg : ∀ p q, lam p = lam q → g p = g q) (e : ι → ι → ℝ) (l q : ι)
    (h : ((Φ.transpose * U).transpose *
      (Matrix.of fun p q => if g p = g q then ∑ s, Φ s p * e q s else 0 : Matrix ι ι ℝ)) l q ≠ 0) :
    ((Φ.transpose * U).transpose *
      (Matrix.of fun p q => if g p = g q then ∑ s, Φ s p * e q s else 0 : Matrix ι ι ℝ)) l q
      = ∑ s, U s l * e q s := by
  rw [Matrix.mul_apply] at h ⊢
  obtain ⟨p0, -, hp0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hp0a : (Φ.transpose * U) p0 l ≠ 0 := by
    intro h0
    apply hp0
    rw [Matrix.transpose_apply, h0, zero_mul]
  have hp0b : g p0 = g q := by
    by_contra hne
    apply hp0
    rw [Matrix.of_apply, ite_eq_right hne, mul_zero]
  have hterm : ∀ p, (Φ.transpose * U).transpose l p *
      (Matrix.of fun p q => if g p = g q then ∑ s, Φ s p * e q s else 0 : Matrix ι ι ℝ) p q
      = (Φ.transpose * U) p l * ∑ s, Φ s p * e q s := by
    intro p
    rw [Matrix.transpose_apply, Matrix.of_apply]
    by_cases hp : (Φ.transpose * U) p l = 0
    · rw [hp, zero_mul, zero_mul]
    · have hgp : g p = g q := by
        rw [← hp0b]
        exact hg p p0 ((hO p l hp).trans (hO p0 l hp0a).symm)
      rw [ite_eq_left hgp]
  have hΦO : Φ * (Φ.transpose * U) = U := by rw [← Matrix.mul_assoc, hΦ', Matrix.one_mul]
  calc ∑ p, (Φ.transpose * U).transpose l p *
        (Matrix.of fun p q => if g p = g q then ∑ s, Φ s p * e q s else 0 : Matrix ι ι ℝ) p q
      = ∑ p, (Φ.transpose * U) p l * ∑ s, Φ s p * e q s :=
        Finset.sum_congr rfl fun p _ => hterm p
    _ = ∑ p, ∑ s, (Φ.transpose * U) p l * (Φ s p * e q s) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ s, ∑ p, (Φ.transpose * U) p l * (Φ s p * e q s) := Finset.sum_comm
    _ = ∑ s, (Φ * (Φ.transpose * U)) s l * e q s := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring
    _ = ∑ s, U s l * e q s := by rw [hΦO]

/-- A nonzero determinant has a nonzero term in the Leibniz formula. -/
theorem obs_exists_perm (M : Matrix ι ι ℝ) (h : M.det ≠ 0) :
    ∃ σ : Equiv.Perm ι, ∀ i, M (σ i) i ≠ 0 := by
  rw [Matrix.det_apply] at h
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨σ, fun i hi => hσ ?_⟩
  have hp : ∏ k, M (σ k) k = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
  rw [hp, smul_zero]

/-- The determinant of the observations: rows of the transposed matrix of joint eigenvalues,
permuted and rescaled by nonzero factors. -/
theorem obs_det_ne_zero (β : ι → ι → ℝ)
    (hW : (Matrix.of fun i l => β i l : Matrix ι ι ℝ).det ≠ 0)
    (σ : Equiv.Perm ι) (v : ι → ℝ) (hv : ∀ i, v i ≠ 0) :
    (Matrix.of fun i j => v i * β j (σ i) : Matrix ι ι ℝ).det ≠ 0 := by
  have h1 : (Matrix.of fun i j => v i * β j (σ i) : Matrix ι ι ℝ)
      = Matrix.of fun i j => v i *
        ((Matrix.of fun i l => β i l : Matrix ι ι ℝ).transpose.submatrix σ id) i j := rfl
  rw [h1, Matrix.det_mul_column, Matrix.det_permute, Matrix.det_transpose]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hv i) (mul_ne_zero ?_ hW)
  exact Int.cast_ne_zero.mpr (Units.ne_zero _)

end observe

theorem exists_observation {ι γ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq γ]
    (B0 : ι → Matrix ι ι ℝ) (sym : ∀ j, (B0 j).transpose = B0 j)
    (comm : ∀ i j, B0 i * B0 j = B0 j * B0 i) (gram : traceGram B0 ≠ 0)
    (Φ T0 : Matrix ι ι ℝ) (hΦ : Φ.transpose * Φ = 1) (hT : ∀ j, T0 * B0 j = B0 j * T0)
    (lam : ι → ℝ) (hTΦ : T0 * Φ = Φ * Matrix.diagonal lam)
    (g : ι → γ) (hg : ∀ p q, lam p = lam q → g p = g q)
    (d a : ι → ℕ) (e : ι → ι → ℝ) (he : ∀ q s, e q s ≠ 0 → d s ≤ a q)
    (hZ : (Matrix.of fun p q => if g p = g q then ∑ s, Φ s p * e q s else 0).det ≠ 0) :
    ∃ (y : ι → ι → ℝ) (τ : ι → ι),
      (Matrix.of fun i j => ∑ s, B0 j (τ i) s * y i s).det ≠ 0 ∧ ∑ i, d (τ i) ≤ ∑ q, a q := by
  -- the joint frame of the family
  obtain ⟨U, β, hU, hU', hBU, hB⟩ := jnt_exists_joint_orthogonal_full B0 sym comm
  have hW : (Matrix.of fun i l => β i l : Matrix ι ι ℝ).det ≠ 0 :=
    obs_det_frame_ne_zero B0 U β hU hB gram
  have hsep : ∀ l l', l ≠ l' → ∃ j, β j l ≠ β j l' := fun l l' hll => obs_separate β hW hll
  -- `T0` is diagonal in the joint frame
  obtain ⟨θ, hTU⟩ := obs_commutant_diagonal B0 sym U β hU' hBU hsep T0 hT
  have hΦ' : Φ * Φ.transpose = 1 := mul_eq_one_comm.mp hΦ
  have hO : ∀ p l, (Φ.transpose * U) p l ≠ 0 → lam p = θ l :=
    obs_eigenvalue_eq Φ T0 U hΦ hΦ' lam θ hTΦ hTU
  -- the change of frame `O = Φᵀ U` is orthogonal
  have hOO : (Φ.transpose * U).transpose * (Φ.transpose * U) = 1 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Φ, hΦ', Matrix.one_mul, hU]
  have hdetO : (Φ.transpose * U).transpose.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hOO
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hMx : ((Φ.transpose * U).transpose *
      (Matrix.of fun p q => if g p = g q then ∑ s, Φ s p * e q s else 0 : Matrix ι ι ℝ)).det
      ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hdetO hZ
  -- a nonzero term of the Leibniz formula
  obtain ⟨σ, hσ⟩ := obs_exists_perm _ hMx
  have hkey : ∀ q, ∑ s, U s (σ q) * e q s ≠ 0 := by
    intro q
    rw [← obs_truncation Φ U hΦ' lam θ hO g hg e (σ q) q (hσ q)]
    exact hσ q
  have hex : ∀ q, ∃ t, U t (σ q) * e q t ≠ 0 := by
    intro q
    obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hkey q)
    exact ⟨t, ht⟩
  choose τ hτ using hex
  refine ⟨fun q s => U s (σ q), τ, ?_, ?_⟩
  · have hEq : (Matrix.of fun i j => ∑ s, B0 j (τ i) s * U s (σ i) : Matrix ι ι ℝ)
        = Matrix.of fun i j => U (τ i) (σ i) * β j (σ i) := by
      ext i j
      rw [Matrix.of_apply, Matrix.of_apply, ← Matrix.mul_apply, hBU j, Matrix.mul_diagonal]
    rw [hEq]
    exact obs_det_ne_zero β hW σ (fun i => U (τ i) (σ i)) fun i => left_ne_zero_of_mul (hτ i)
  · exact Finset.sum_le_sum fun q _ => he q (τ q) (right_ne_zero_of_mul (hτ q))

end XXZ.Step37
