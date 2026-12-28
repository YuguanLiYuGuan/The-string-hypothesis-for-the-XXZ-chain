import Mathlib
import XXZ.Step37Defs
import XXZ.Step37Joint
import XXZ.Step37Decay
import XXZ.Step37Observe

/-! Step 37. The abstract degree theorem.

`B j` are `D = card ι` polynomial matrices in one variable `x`: symmetric, pairwise commuting, and
commuting with `H(x) = K + x diag(k)`. The function `d` is a depth on the index set: `K` connects
`s` only to `s'` with `d s' ≤ d s + 1`, and every index with `k = κ` has depth at least `Hh κ`.
If `D` linear observations of the form `B ↦ (row τ i of B) · y i` are independent on the family,
then the degree of the trace Gram determinant is at least `2 (∑ Hh (k s) - ∑ d (τ i))`.

* `natDegree_traceGram_ge`: the abstract degree theorem.

Auxiliary statements, all with the prefix `deg_`:

* `deg_abs_det_le`: the Leibniz estimate for a matrix with `|N i l| ≤ δ ^ (e l - a i) * Y i`.
* `deg_arith`: the arithmetic that combines the estimate with the two determinant identities.
* `deg_natDegree_of_claim`: the polynomial comparison.
* `deg_eval_det`, `deg_map_mul`, `deg_eval_traceGram`, `deg_eval_obs`, `deg_eval_H`: evaluation
  of the polynomial data at a real number.
* `deg_traceGram_frame`, `deg_obs_frame`: the trace Gram determinant and the determinant of the
  observations in a joint orthonormal frame.
* `deg_cluster`: the columns of an orthogonal eigenframe of `K + z diag(k)` decay away from their
  clusters, and the clusters are counted correctly.
* `deg_pointwise_frame`, `deg_pointwise`: the bound at a fixed real number. -/
noncomputable section
open Finset Real Polynomial
namespace XXZ.Step37

/-! ### Arithmetic and the polynomial comparison -/

/-- The arithmetic of the last step of the pointwise bound. -/
theorem deg_arith (z R c dN dW : ℝ) (H : ℕ) (hz : 0 < z)
    (h : |dN| ≤ c * (2 * R / z) ^ H) :
    z ^ (2 * H) * (dN * dW) ^ 2 ≤ c ^ 2 * (2 * R) ^ (2 * H) * dW ^ 2 := by
  have h1 : dN ^ 2 ≤ (c * (2 * R / z) ^ H) ^ 2 := by
    rw [← sq_abs dN]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have h3 : z * (2 * R / z) = 2 * R := mul_div_cancel₀ _ hz.ne'
  have h2 : z ^ (2 * H) * (c * (2 * R / z) ^ H) ^ 2 = c ^ 2 * (2 * R) ^ (2 * H) := by
    calc z ^ (2 * H) * (c * (2 * R / z) ^ H) ^ 2
        = c ^ 2 * (z * (2 * R / z)) ^ (2 * H) := by
          rw [mul_pow c, ← pow_mul, mul_comm H 2, mul_pow z]
          ring
      _ = c ^ 2 * (2 * R) ^ (2 * H) := by rw [h3]
  calc z ^ (2 * H) * (dN * dW) ^ 2 = z ^ (2 * H) * dN ^ 2 * dW ^ 2 := by ring
    _ ≤ z ^ (2 * H) * (c * (2 * R / z) ^ H) ^ 2 * dW ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (pow_nonneg hz.le _))
          (sq_nonneg _)
    _ = c ^ 2 * (2 * R) ^ (2 * H) * dW ^ 2 := by rw [h2]

/-- The polynomial comparison: if `z ^ (2H) F(z)² ≤ c G(z)` for all large real `z` and `F ≠ 0`,
then `G` has degree at least `2H`. -/
theorem deg_natDegree_of_claim (F G : ℝ[X]) (H : ℕ) (c z0 : ℝ) (hF : F ≠ 0)
    (h : ∀ z : ℝ, z0 ≤ z → z ^ (2 * H) * F.eval z ^ 2 ≤ c * G.eval z) :
    2 * H ≤ G.natDegree := by
  have hX : (X : ℝ[X]) ^ (2 * H) ≠ 0 := pow_ne_zero _ X_ne_zero
  have hF2 : F ^ 2 ≠ 0 := pow_ne_zero _ hF
  have hev : ∀ z : ℝ, ((X : ℝ[X]) ^ (2 * H) * F ^ 2).eval z = z ^ (2 * H) * F.eval z ^ 2 := by
    intro z
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X]
  have h0 : ∀ᶠ z in Filter.atTop, 0 ≤ ((X : ℝ[X]) ^ (2 * H) * F ^ 2).eval z := by
    refine Filter.Eventually.of_forall fun z => ?_
    rw [hev, pow_mul]
    exact mul_nonneg (pow_nonneg (sq_nonneg z) _) (sq_nonneg _)
  have h1 : ∀ᶠ z in Filter.atTop, ((X : ℝ[X]) ^ (2 * H) * F ^ 2).eval z ≤ c * G.eval z := by
    refine Filter.eventually_atTop.mpr ⟨z0, fun z hz => ?_⟩
    rw [hev]
    exact h z hz
  have hle := natDegree_le_of_eventually_le _ _ c (mul_ne_zero hX hF2) h0 h1
  calc 2 * H = ((X : ℝ[X]) ^ (2 * H)).natDegree := (Polynomial.natDegree_X_pow _).symm
    _ ≤ ((X : ℝ[X]) ^ (2 * H)).natDegree + (F ^ 2).natDegree := Nat.le_add_right _ _
    _ = ((X : ℝ[X]) ^ (2 * H) * F ^ 2).natDegree := (Polynomial.natDegree_mul hX hF2).symm
    _ ≤ G.natDegree := hle

section degree
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The Leibniz estimate -/

/-- The Leibniz estimate: a matrix with `|N i l| ≤ δ ^ (e l - a i) * Y i`, `0 ≤ δ ≤ 1`, has
determinant at most `D! (∏ Y) δ ^ (∑ e - ∑ a)`. -/
theorem deg_abs_det_le (N : Matrix ι ι ℝ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (e a : ι → ℕ)
    (Y : ι → ℝ) (hY : ∀ i, 0 ≤ Y i) (hN : ∀ i l, |N i l| ≤ δ ^ (e l - a i) * Y i) :
    |N.det| ≤ ((Fintype.card ι).factorial : ℝ) * (∏ i, Y i) * δ ^ (∑ l, e l - ∑ i, a i) := by
  have hterm : ∀ σ : Equiv.Perm ι,
      |Equiv.Perm.sign σ • ∏ i, N.transpose (σ i) i|
        ≤ (∏ i, Y i) * δ ^ (∑ l, e l - ∑ i, a i) := by
    intro σ
    have h1 : |Equiv.Perm.sign σ • ∏ i, N.transpose (σ i) i| = ∏ i, |N i (σ i)| := by
      have h2 : ∏ i, N.transpose (σ i) i = ∏ i, N i (σ i) := rfl
      rw [h2, ← Finset.abs_prod]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · rw [h, one_smul]
      · rw [h, Units.neg_smul, one_smul, abs_neg]
    rw [h1]
    have hexp : ∑ l, e l - ∑ i, a i ≤ ∑ i, (e (σ i) - a i) := by
      rw [tsub_le_iff_right, ← Finset.sum_add_distrib, ← Equiv.sum_comp σ e]
      exact Finset.sum_le_sum fun i _ => le_tsub_add
    calc ∏ i, |N i (σ i)| ≤ ∏ i, (δ ^ (e (σ i) - a i) * Y i) :=
          Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => hN i (σ i)
      _ = δ ^ (∑ i, (e (σ i) - a i)) * ∏ i, Y i := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      _ ≤ δ ^ (∑ l, e l - ∑ i, a i) * ∏ i, Y i :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hδ0 hδ1 hexp)
            (Finset.prod_nonneg fun i _ => hY i)
      _ = (∏ i, Y i) * δ ^ (∑ l, e l - ∑ i, a i) := mul_comm _ _
  rw [← Matrix.det_transpose, Matrix.det_apply]
  calc |∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ i, N.transpose (σ i) i|
      ≤ ∑ σ : Equiv.Perm ι, |Equiv.Perm.sign σ • ∏ i, N.transpose (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, (∏ i, Y i) * δ ^ (∑ l, e l - ∑ i, a i) :=
        Finset.sum_le_sum fun σ _ => hterm σ
    _ = ((Fintype.card ι).factorial : ℝ) * (∏ i, Y i) * δ ^ (∑ l, e l - ∑ i, a i) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul, mul_assoc]

/-! ### Evaluation of the polynomial data -/

/-- Evaluation commutes with the determinant. -/
theorem deg_eval_det (M : Matrix ι ι ℝ[X]) (z : ℝ) :
    M.det.eval z = (M.map (Polynomial.eval z)).det := by
  have h := RingHom.map_det (Polynomial.evalRingHom z) M
  rw [RingHom.mapMatrix_apply, Polynomial.coe_evalRingHom] at h
  exact h

omit [DecidableEq ι] in
/-- Evaluation commutes with the product of matrices. -/
theorem deg_map_mul (M N : Matrix ι ι ℝ[X]) (z : ℝ) :
    (M * N).map (Polynomial.eval z) = M.map (Polynomial.eval z) * N.map (Polynomial.eval z) := by
  have h := Matrix.map_mul (L := M) (M := N) (f := Polynomial.evalRingHom z)
  rw [Polynomial.coe_evalRingHom] at h
  exact h

/-- Evaluation of the trace Gram determinant. -/
theorem deg_eval_traceGram (B : ι → Matrix ι ι ℝ[X]) (z : ℝ) :
    (traceGram B).eval z = traceGram fun j => (B j).map (Polynomial.eval z) := by
  unfold traceGram
  rw [deg_eval_det]
  congr 1
  ext i j
  rw [Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, ← deg_map_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, Polynomial.eval_finsetSum]

/-- Evaluation of the determinant of the observations. -/
theorem deg_eval_obs (B : ι → Matrix ι ι ℝ[X]) (y : ι → ι → ℝ) (τ : ι → ι) (z : ℝ) :
    (Matrix.of fun i j => ∑ s, B j (τ i) s * C (y i s) : Matrix ι ι ℝ[X]).det.eval z
      = (Matrix.of fun i j => ∑ s, ((B j).map (Polynomial.eval z)) (τ i) s * y i s :
          Matrix ι ι ℝ).det := by
  rw [deg_eval_det]
  congr 1
  ext i j
  simp only [Matrix.map_apply, Matrix.of_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C]

omit [Fintype ι] in
/-- Evaluation of the polynomial matrix `K + x diag(k)`. -/
theorem deg_eval_H (K : Matrix ι ι ℝ) (k : ι → ℕ) (z : ℝ) :
    (K.map C + Matrix.diagonal fun s => C (k s : ℝ) * X : Matrix ι ι ℝ[X]).map
        (Polynomial.eval z)
      = K + Matrix.diagonal fun s => z * (k s : ℝ) := by
  ext s s'
  rw [Matrix.map_apply, Matrix.add_apply, Matrix.add_apply, Matrix.map_apply,
    Polynomial.eval_add, Polynomial.eval_C]
  by_cases h : s = s'
  · subst h
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, mul_comm]
  · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h, Polynomial.eval_zero]

/-! ### The determinants in a joint frame -/

/-- The trace Gram determinant of a family that is diagonal in a joint orthonormal frame is the
square of the determinant of the matrix of joint eigenvalues. -/
theorem deg_traceGram_frame (A : ι → Matrix ι ι ℝ) (U : Matrix ι ι ℝ) (β : ι → ι → ℝ)
    (hU : U.transpose * U = 1) (hA : ∀ j, A j = U * Matrix.diagonal (β j) * U.transpose) :
    traceGram A = (Matrix.of fun i l => β i l : Matrix ι ι ℝ).det ^ 2 := by
  have hG : (Matrix.of fun i j => (A i * A j).trace : Matrix ι ι ℝ)
      = (Matrix.of fun i l => β i l : Matrix ι ι ℝ)
        * (Matrix.of fun i l => β i l : Matrix ι ι ℝ).transpose := by
    ext i j
    rw [Matrix.of_apply, hA i, hA j, obs_trace_mul U hU, Matrix.mul_apply]
    rfl
  unfold traceGram
  rw [hG, Matrix.det_mul, Matrix.det_transpose, sq]

/-- The determinant of the observations in a joint frame. -/
theorem deg_obs_frame (A : ι → Matrix ι ι ℝ) (U : Matrix ι ι ℝ) (β : ι → ι → ℝ)
    (hA : ∀ j, A j = U * Matrix.diagonal (β j) * U.transpose) (y : ι → ι → ℝ) (τ : ι → ι) :
    (Matrix.of fun i j => ∑ s, A j (τ i) s * y i s : Matrix ι ι ℝ).det
      = (Matrix.of fun i l => U (τ i) l * ∑ s, U s l * y i s : Matrix ι ι ℝ).det
        * (Matrix.of fun i l => β i l : Matrix ι ι ℝ).det := by
  have h : (Matrix.of fun i j => ∑ s, A j (τ i) s * y i s : Matrix ι ι ℝ)
      = (Matrix.of fun i l => U (τ i) l * ∑ s, U s l * y i s : Matrix ι ι ℝ)
        * (Matrix.of fun i l => β i l : Matrix ι ι ℝ).transpose := by
    ext i j
    rw [Matrix.of_apply, Matrix.mul_apply]
    simp only [Matrix.of_apply, Matrix.transpose_apply]
    rw [hA j]
    calc ∑ s, (U * Matrix.diagonal (β j) * U.transpose) (τ i) s * y i s
        = ∑ s, ∑ l, U (τ i) l * β j l * U s l * y i s := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Matrix.mul_diagonal, Matrix.transpose_apply]
      _ = ∑ l, ∑ s, U (τ i) l * β j l * U s l * y i s := Finset.sum_comm
      _ = ∑ l, U (τ i) l * (∑ s, U s l * y i s) * β j l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          ring
  rw [h, Matrix.det_mul, Matrix.det_transpose]

/-! ### Decay of an orthogonal eigenframe and the count of the clusters -/

/-- The columns of an orthogonal eigenframe `U` of `K + z diag(k)` decay away from the cluster of
their eigenvalue, and every cluster has as many columns as rows. -/
theorem deg_cluster (K : Matrix ι ι ℝ) (k d : ι → ℕ) (Hh : ℕ → ℕ)
    (hop : ∀ s s', K s s' ≠ 0 → d s' ≤ d s + 1) (run : ∀ s, Hh (k s) ≤ d s)
    (R : ℝ) (hR0 : 0 ≤ R) (hR : ∀ s, ∑ s', |K s s'| ≤ R) (z : ℝ)
    (hz : 2 * R * ((Fintype.card ι : ℝ) + 1) + 1 ≤ z)
    (U : Matrix ι ι ℝ) (hU : U.transpose * U = 1) (θ : ι → ℝ)
    (hHU : (K + Matrix.diagonal fun s => z * (k s : ℝ)) * U = U * Matrix.diagonal θ) :
    ∃ cl : ι → ℕ, (∀ s l, |U s l| ≤ (2 * R / z) ^ (Hh (cl l) - d s)) ∧
      ∑ l, Hh (cl l) = ∑ s, Hh (k s) := by
  have hD0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hRD : 0 ≤ 2 * R * (Fintype.card ι : ℝ) := mul_nonneg (mul_nonneg zero_le_two hR0) hD0
  have hz0 : 0 < z := by linarith
  have hδ0 : 0 ≤ 2 * R / z := div_nonneg (mul_nonneg zero_le_two hR0) hz0.le
  have hδD : 2 * R / z * (Fintype.card ι : ℝ) < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hz0]
    linarith
  have hsmall : (Fintype.card ι : ℝ) ^ 2 * (2 * R / z) ^ 2 < 1 := by
    have h1 : (2 * R / z * (Fintype.card ι : ℝ)) ^ 2 < 1 :=
      pow_lt_one₀ (mul_nonneg hδ0 hD0) hδD two_ne_zero
    calc (Fintype.card ι : ℝ) ^ 2 * (2 * R / z) ^ 2
        = (2 * R / z * (Fintype.card ι : ℝ)) ^ 2 := by ring
      _ < 1 := h1
  -- the eigenvalue equation for the columns
  have hv : ∀ l s, ∑ s', K s s' * U s' l + z * (k s : ℝ) * U s l = θ l * U s l := by
    intro l s
    have h := congrFun (congrFun hHU s) l
    rw [Matrix.add_mul, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.mul_apply] at h
    rw [h, mul_comm]
  -- the entries are bounded by one
  have hb : ∀ l s, |U s l| ≤ 1 := by
    intro l s
    have hcol : ∑ s', U s' l ^ 2 = 1 := by
      have h1 := congrFun (congrFun hU l) l
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
      refine Eq.trans (Finset.sum_congr rfl fun s' _ => ?_) h1
      rw [Matrix.transpose_apply, sq]
    have h2 : U s l ^ 2 ≤ ∑ s', U s' l ^ 2 :=
      Finset.single_le_sum (f := fun s' => U s' l ^ 2) (fun s' _ => sq_nonneg _)
        (Finset.mem_univ s)
    rw [hcol] at h2
    exact (sq_le_one_iff_abs_le_one _).mp h2
  choose cl hcl using fun l => exists_cluster z (θ l)
  refine ⟨cl, fun s l => ?_, ?_⟩
  · exact eigen_decay K k d Hh hop run R hR z hz0 (θ l) (fun s => U s l) (hv l) (hb l) (cl l)
      (fun s hs => hcl l (k s) hs) s
  · have hdec : ∀ s l, k s ≠ cl l → |U s l| ≤ 2 * R / z := by
      intro s l hs
      have hop' : ∀ s s', K s s' ≠ 0 →
          (if k s' = cl l then 1 else 0) ≤ (if k s = cl l then 1 else 0) + 1 := by
        intro s s' _
        split_ifs <;> omega
      have h := eigen_decay K k (fun s => if k s = cl l then 1 else 0)
        (fun m => if m = cl l then 1 else 0) hop' (fun s => le_refl _) R hR z hz0 (θ l)
        (fun s => U s l) (hv l) (hb l) (cl l) (fun s hs => hcl l (k s) hs) s
      simpa only [hs, ite_true, ite_false, tsub_zero, pow_one, eq_self_iff_true] using h
    exact sum_cluster k cl (cluster_count k U hU cl (2 * R / z) hδ0 hsmall hdec) Hh

/-! ### The pointwise bound -/

/-- The pointwise bound, with the joint eigenvector data as hypotheses. -/
theorem deg_pointwise_frame (K : Matrix ι ι ℝ) (k d : ι → ℕ) (Hh : ℕ → ℕ)
    (hop : ∀ s s', K s s' ≠ 0 → d s' ≤ d s + 1) (run : ∀ s, Hh (k s) ≤ d s)
    (R : ℝ) (hR0 : 0 ≤ R) (hR : ∀ s, ∑ s', |K s s'| ≤ R) (z : ℝ)
    (hz : 2 * R * ((Fintype.card ι : ℝ) + 1) + 1 ≤ z)
    (A : ι → Matrix ι ι ℝ) (symA : ∀ j, (A j).transpose = A j)
    (commHA : ∀ j, A j * (K + Matrix.diagonal fun s => z * (k s : ℝ))
      = (K + Matrix.diagonal fun s => z * (k s : ℝ)) * A j)
    (U : Matrix ι ι ℝ) (β : ι → ι → ℝ) (hU : U.transpose * U = 1) (hU' : U * U.transpose = 1)
    (hAU : ∀ j, A j * U = U * Matrix.diagonal (β j))
    (y : ι → ι → ℝ) (τ : ι → ι) :
    z ^ (2 * (∑ s, Hh (k s) - ∑ i, d (τ i)))
        * ((Matrix.of fun i l => U (τ i) l * ∑ s, U s l * y i s : Matrix ι ι ℝ).det
            * (Matrix.of fun i l => β i l : Matrix ι ι ℝ).det) ^ 2
      ≤ (((Fintype.card ι).factorial : ℝ) * ∏ i, ∑ s, |y i s|) ^ 2
          * (2 * R) ^ (2 * (∑ s, Hh (k s) - ∑ i, d (τ i)))
          * (Matrix.of fun i l => β i l : Matrix ι ι ℝ).det ^ 2 := by
  by_cases hW0 : (Matrix.of fun i l => β i l : Matrix ι ι ℝ).det = 0
  · rw [hW0]
    simp
  · have hsep : ∀ l l', l ≠ l' → ∃ j, β j l ≠ β j l' := fun l l' hll => obs_separate β hW0 hll
    obtain ⟨θ, hθ⟩ := obs_commutant_diagonal A symA U β hU' hAU hsep
      (K + Matrix.diagonal fun s => z * (k s : ℝ)) fun j => (commHA j).symm
    obtain ⟨cl, hcl, hsum⟩ := deg_cluster K k d Hh hop run R hR0 hR z hz U hU θ hθ
    have hD0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have hRD : 0 ≤ 2 * R * (Fintype.card ι : ℝ) := mul_nonneg (mul_nonneg zero_le_two hR0) hD0
    have hz0 : 0 < z := by linarith
    have hδ0 : 0 ≤ 2 * R / z := div_nonneg (mul_nonneg zero_le_two hR0) hz0.le
    have hδ1 : 2 * R / z ≤ 1 := by
      rw [div_le_one hz0]
      linarith
    have hb : ∀ s l, |U s l| ≤ 1 := fun s l => le_trans (hcl s l) (pow_le_one₀ hδ0 hδ1)
    have hNb : ∀ i l,
        |(Matrix.of fun i l => U (τ i) l * ∑ s, U s l * y i s : Matrix ι ι ℝ) i l|
          ≤ (2 * R / z) ^ (Hh (cl l) - d (τ i)) * ∑ s, |y i s| := by
      intro i l
      rw [Matrix.of_apply, abs_mul]
      refine mul_le_mul (hcl (τ i) l) ?_ (abs_nonneg _) (pow_nonneg hδ0 _)
      calc |∑ s, U s l * y i s| ≤ ∑ s, |U s l * y i s| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s, |y i s| := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [abs_mul]
          calc |U s l| * |y i s| ≤ 1 * |y i s| :=
                mul_le_mul_of_nonneg_right (hb s l) (abs_nonneg _)
            _ = |y i s| := one_mul _
    have hdet : |(Matrix.of fun i l => U (τ i) l * ∑ s, U s l * y i s : Matrix ι ι ℝ).det|
        ≤ ((Fintype.card ι).factorial : ℝ) * (∏ i, ∑ s, |y i s|)
          * (2 * R / z) ^ (∑ s, Hh (k s) - ∑ i, d (τ i)) := by
      have h := deg_abs_det_le
        (Matrix.of fun i l => U (τ i) l * ∑ s, U s l * y i s : Matrix ι ι ℝ)
        (2 * R / z) hδ0 hδ1 (fun l => Hh (cl l)) (fun i => d (τ i)) (fun i => ∑ s, |y i s|)
        (fun i => Finset.sum_nonneg fun s _ => abs_nonneg _) hNb
      simpa only [hsum] using h
    exact deg_arith z R _ _ _ _ hz0 hdet

/-- The pointwise bound: for a commuting family `A` of real symmetric matrices that commute with
`K + z diag(k)`, `z` large. -/
theorem deg_pointwise (K : Matrix ι ι ℝ) (k d : ι → ℕ) (Hh : ℕ → ℕ)
    (hop : ∀ s s', K s s' ≠ 0 → d s' ≤ d s + 1) (run : ∀ s, Hh (k s) ≤ d s)
    (R : ℝ) (hR0 : 0 ≤ R) (hR : ∀ s, ∑ s', |K s s'| ≤ R) (z : ℝ)
    (hz : 2 * R * ((Fintype.card ι : ℝ) + 1) + 1 ≤ z)
    (A : ι → Matrix ι ι ℝ) (symA : ∀ j, (A j).transpose = A j)
    (commA : ∀ i j, A i * A j = A j * A i)
    (commHA : ∀ j, A j * (K + Matrix.diagonal fun s => z * (k s : ℝ))
      = (K + Matrix.diagonal fun s => z * (k s : ℝ)) * A j)
    (y : ι → ι → ℝ) (τ : ι → ι) :
    z ^ (2 * (∑ s, Hh (k s) - ∑ i, d (τ i)))
        * (Matrix.of fun i j => ∑ s, A j (τ i) s * y i s : Matrix ι ι ℝ).det ^ 2
      ≤ (((Fintype.card ι).factorial : ℝ) * ∏ i, ∑ s, |y i s|) ^ 2
          * (2 * R) ^ (2 * (∑ s, Hh (k s) - ∑ i, d (τ i))) * traceGram A := by
  obtain ⟨U, β, hU, hU', hAU, hA⟩ := jnt_exists_joint_orthogonal_full A symA commA
  rw [deg_traceGram_frame A U β hU hA, deg_obs_frame A U β hA y τ]
  exact deg_pointwise_frame K k d Hh hop run R hR0 hR z hz A symA commHA U β hU hU' hAU y τ

end degree

/-! ### The abstract degree theorem -/

theorem natDegree_traceGram_ge {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    (k d : ι → ℕ)
    (Hh : ℕ → ℕ) (B : ι → Matrix ι ι ℝ[X]) (y : ι → ι → ℝ) (τ : ι → ι)
    (hop : ∀ s s', K s s' ≠ 0 → d s' ≤ d s + 1) (run : ∀ s, Hh (k s) ≤ d s)
    (sym : ∀ j, (B j).transpose = B j) (comm : ∀ i j, B i * B j = B j * B i)
    (commH : ∀ j, B j * (K.map C + Matrix.diagonal fun s => C (k s : ℝ) * X)
        = (K.map C + Matrix.diagonal fun s => C (k s : ℝ) * X) * B j)
    (hF : (Matrix.of fun i j => ∑ s, B j (τ i) s * C (y i s)).det ≠ 0) :
    2 * (∑ s, Hh (k s) - ∑ i, d (τ i)) ≤ (traceGram B).natDegree := by
  have hR0 : 0 ≤ ∑ s, ∑ s', |K s s'| :=
    Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun s' _ => abs_nonneg _
  have hR : ∀ s, ∑ s', |K s s'| ≤ ∑ s, ∑ s', |K s s'| := fun s =>
    Finset.single_le_sum (f := fun s => ∑ s', |K s s'|)
      (fun s _ => Finset.sum_nonneg fun s' _ => abs_nonneg _) (Finset.mem_univ s)
  refine deg_natDegree_of_claim _ (traceGram B) _
    ((((Fintype.card ι).factorial : ℝ) * ∏ i, ∑ s, |y i s|) ^ 2
      * (2 * ∑ s, ∑ s', |K s s'|) ^ (2 * (∑ s, Hh (k s) - ∑ i, d (τ i))))
    (2 * (∑ s, ∑ s', |K s s'|) * ((Fintype.card ι : ℝ) + 1) + 1) hF fun z hz => ?_
  have symA : ∀ j, ((B j).map (Polynomial.eval z)).transpose = (B j).map (Polynomial.eval z) := by
    intro j
    rw [← Matrix.transpose_map, sym j]
  have commA : ∀ i j, (B i).map (Polynomial.eval z) * (B j).map (Polynomial.eval z)
      = (B j).map (Polynomial.eval z) * (B i).map (Polynomial.eval z) := by
    intro i j
    rw [← deg_map_mul, ← deg_map_mul, comm i j]
  have commHA : ∀ j, (B j).map (Polynomial.eval z)
        * (K + Matrix.diagonal fun s => z * (k s : ℝ))
      = (K + Matrix.diagonal fun s => z * (k s : ℝ)) * (B j).map (Polynomial.eval z) := by
    intro j
    rw [← deg_eval_H K k z, ← deg_map_mul, ← deg_map_mul, commH j]
  rw [deg_eval_traceGram, deg_eval_obs]
  exact deg_pointwise K k d Hh hop run (∑ s, ∑ s', |K s s'|) hR0 hR z hz
    (fun j => (B j).map (Polynomial.eval z)) symA commA commHA y τ

end XXZ.Step37
