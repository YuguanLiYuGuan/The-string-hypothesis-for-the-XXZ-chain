import Mathlib
import XXZ.Step36Germ

/-! Step 36, general part 9. The slopes at a real point and a frame that realizes them.

Let `A`, `B` be real symmetric and let `μ` be an analytic root family of `A + tB` at `t = 0`.
`exists_frame` produces an orthogonal matrix `V` and a permutation `π` such that

* `A V = V diag(μ_{π i}(0))`;
* inside every eigenspace of `A` the compressed matrix `Vᵀ B V` is diagonal, and its diagonal
  entries are the slopes `μ_{π i}'(0)`.

This is section 4 of `axis_route.md` (first-order degenerate perturbation theory) together with
the choice of the frame. The proof is a limit argument instead of a determinant expansion:
take orthonormal eigenvectors `u_j(t)` of `A + tB`, let `t → 0` along an ultrafilter (the entries
are bounded by 1), and pair the eigenvalue equation at `t` with a limit vector `v_i` of the same
energy,

  `⟨v_i, B u_j(t)⟩ = (μ_{π j}(t) - μ_{π j}(0)) / t · ⟨v_i, u_j(t)⟩`.

Nothing here refers to the XXZ chain. -/
noncomputable section
open Polynomial Finset Filter Topology
namespace XXZ.Pencil

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Orthogonal diagonalization of a real symmetric matrix, in matrix form. -/
theorem exists_orthogonal_diag {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    ∃ (U : Matrix ι ι ℝ) (m : ι → ℝ), U.transpose * U = 1 ∧ H * U = U * Matrix.diagonal m ∧
      H.charpoly = ∏ i, (X - C (m i)) := by
  refine ⟨(hH.eigenvectorUnitary : Matrix ι ι ℝ), hH.eigenvalues, ?_, ?_, ?_⟩
  · have h := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  · ext i j
    have h := congrFun (hH.mulVec_eigenvectorBasis j) i
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    simpa [Matrix.mulVec, dotProduct, mul_comm] using h
  · simpa using hH.charpoly_eq

/-- The entries of an orthogonal matrix are at most 1 in absolute value. -/
theorem abs_entry_le_one {U : Matrix ι ι ℝ} (hU : U.transpose * U = 1) (i j : ι) :
    |U i j| ≤ 1 := by
  have h := congrFun (congrFun hU j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h2 : U i j ^ 2 ≤ 1 := by
    rw [← h]
    have h3 : U i j ^ 2 = U.transpose j i * U i j := by
      rw [Matrix.transpose_apply]
      ring
    rw [h3]
    exact Finset.single_le_sum (f := fun k => U.transpose j k * U k j)
      (fun k _ => by rw [Matrix.transpose_apply]; exact mul_self_nonneg _) (mem_univ i)
  exact (sq_le_one_iff_abs_le_one _).mp h2

/-- **Slopes and frame at a real point.** -/
theorem exists_frame {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {μ : ι → ℝ → ℝ}
    (hμ : RealFamily (A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ)) 0 μ) :
    ∃ (π : Equiv.Perm ι) (V : Matrix ι ι ℝ), V.transpose * V = 1 ∧
      A * V = V * Matrix.diagonal (fun i => μ (π i) 0) ∧
      ∀ i j, μ (π i) 0 = μ (π j) 0 →
        (V.transpose * B * V) i j = if i = j then deriv (μ (π j)) 0 else 0 := by
  classical
  -- diagonalize `A + tB` for every `t`
  have hH : ∀ t : ℝ, (A + t • B).IsHermitian := fun t =>
    hA.add (hB.smul (IsSelfAdjoint.all t))
  choose U m hUU hHU hchar using fun t => exists_orthogonal_diag (hH t)
  -- near 0 the eigenvalues are a permutation of the family
  have hperm : ∀ᶠ t in 𝓝 (0:ℝ), ∃ π : Equiv.Perm ι, ∀ i, m t i = μ (π i) t := by
    filter_upwards [hμ.roots] with t ht
    refine exists_perm_of_prod_eq (f := m t) (g := fun k => μ k t) ?_
    have h4 : A.map (algebraMap ℝ ℂ) + (t:ℂ) • B.map (algebraMap ℝ ℂ) =
        (A + t • B).map (algebraMap ℝ ℂ) := by
      ext i j
      simp
    rw [h4, Matrix.charpoly_map, hchar t] at ht
    apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
    rw [ht, Polynomial.map_prod]
    refine prod_congr rfl fun i _ => ?_
    simp
  -- an ultrafilter converging to 0 through nonzero points
  obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le (𝓝[≠] (0:ℝ))
  have h𝒰0 : (𝒰 : Filter ℝ) ≤ 𝓝 0 := h𝒰.trans nhdsWithin_le_nhds
  obtain ⟨π, hπ⟩ := Ultrafilter.eventually_exists_iff.mp (hperm.filter_mono h𝒰0)
  -- the eigenvector matrices converge along it
  have hlim : ∀ i j, ∃ v : ℝ, Tendsto (fun t => U t i j) 𝒰 (𝓝 v) := by
    intro i j
    obtain ⟨v, -, hv⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map fun t => U t i j)
      (by
        rw [Ultrafilter.coe_map, le_principal_iff]
        exact Filter.mem_map.mpr
          (Eventually.of_forall fun t => abs_le.mp (abs_entry_le_one (hUU t) i j)))
    exact ⟨v, hv⟩
  choose V₀ hV using hlim
  let V : Matrix ι ι ℝ := Matrix.of V₀
  have hVapp : ∀ i j, V i j = V₀ i j := fun _ _ => rfl
  have ht0 : Tendsto (fun t : ℝ => t) 𝒰 (𝓝 0) := h𝒰0
  have hμlim : ∀ j, Tendsto (μ j) 𝒰 (𝓝 (μ j 0)) := fun j =>
    (hμ.analytic j).continuousAt.tendsto.mono_left h𝒰0
  have hslope : ∀ j, Tendsto (slope (μ j) 0) 𝒰 (𝓝 (deriv (μ j) 0)) := fun j =>
    (hasDerivAt_iff_tendsto_slope.mp (hμ.analytic j).differentiableAt.hasDerivAt).mono_left h𝒰
  -- the limit is orthogonal
  have hVV : V.transpose * V = 1 := by
    ext i j
    have hl : Tendsto (fun t => ∑ k, U t k i * U t k j) 𝒰 (𝓝 (∑ k, V₀ k i * V₀ k j)) :=
      tendsto_finsetSum _ fun k _ => (hV k i).mul (hV k j)
    have hconst : (fun t => ∑ k, U t k i * U t k j) = fun _ => (1 : Matrix ι ι ℝ) i j := by
      funext t
      rw [← hUU t, Matrix.mul_apply]
      rfl
    rw [hconst] at hl
    rw [Matrix.mul_apply]
    exact tendsto_nhds_unique hl tendsto_const_nhds
  -- the limit diagonalizes `A`
  have hAV : A * V = V * Matrix.diagonal (fun i => μ (π i) 0) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    have hl : Tendsto (fun t => ∑ k, (A i k + t * B i k) * U t k j) 𝒰
        (𝓝 (∑ k, (A i k + 0 * B i k) * V₀ k j)) :=
      tendsto_finsetSum _ fun k _ => (tendsto_const_nhds.add (ht0.mul_const _)).mul (hV k j)
    have hr : Tendsto (fun t => U t i j * μ (π j) t) 𝒰 (𝓝 (V₀ i j * μ (π j) 0)) :=
      (hV i j).mul (hμlim (π j))
    have heq : (fun t => ∑ k, (A i k + t * B i k) * U t k j) =ᶠ[𝒰]
        fun t => U t i j * μ (π j) t := by
      filter_upwards [hπ] with t ht
      have h := congrFun (congrFun (hHU t) i) j
      rw [Matrix.mul_apply, Matrix.mul_diagonal, ht j] at h
      simpa [Matrix.add_apply, Matrix.smul_apply] using h
    have h := tendsto_nhds_unique_of_eventuallyEq hl hr heq
    simpa [hVapp] using h
  refine ⟨π, V, hVV, hAV, fun i j hij => ?_⟩
  -- the compressed matrix
  have hAt : A.transpose = A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA
  have h1 : V.transpose * A = Matrix.diagonal (fun i => μ (π i) 0) * V.transpose := by
    have h := congrArg Matrix.transpose hAV
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, hAt] at h
  have hG : Tendsto (fun t => ∑ k, V₀ k i * U t k j) 𝒰 (𝓝 ((1 : Matrix ι ι ℝ) i j)) := by
    have hl : Tendsto (fun t => ∑ k, V₀ k i * U t k j) 𝒰 (𝓝 (∑ k, V₀ k i * V₀ k j)) :=
      tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul (hV k j)
    have e : (1 : Matrix ι ι ℝ) i j = ∑ k, V₀ k i * V₀ k j := by
      rw [← hVV, Matrix.mul_apply]
      rfl
    rw [e]
    exact hl
  have hBt : Tendsto (fun t => ∑ k, (V.transpose * B) i k * U t k j) 𝒰
      (𝓝 ((V.transpose * B * V) i j)) := by
    rw [Matrix.mul_apply]
    exact tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul (hV k j)
  have hid : (fun t => ∑ k, (V.transpose * B) i k * U t k j) =ᶠ[𝒰]
      fun t => slope (μ (π j)) 0 t * ∑ k, V₀ k i * U t k j := by
    filter_upwards [hπ, h𝒰 self_mem_nhdsWithin] with t ht htne
    have htne' : t ≠ 0 := htne
    have h3 : Matrix.diagonal (fun i => μ (π i) 0) * (V.transpose * U t) +
        t • (V.transpose * B * U t) = V.transpose * U t * Matrix.diagonal (m t) := by
      calc Matrix.diagonal (fun i => μ (π i) 0) * (V.transpose * U t) +
            t • (V.transpose * B * U t)
          = V.transpose * A * U t + t • (V.transpose * B * U t) := by
            rw [h1, Matrix.mul_assoc (Matrix.diagonal _)]
        _ = V.transpose * ((A + t • B) * U t) := by
            rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.mul_assoc, Matrix.mul_assoc]
        _ = V.transpose * U t * Matrix.diagonal (m t) := by
            rw [hHU t, Matrix.mul_assoc]
    have h4 := congrFun (congrFun h3 i) j
    rw [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
      smul_eq_mul, ht j] at h4
    have h5 : (V.transpose * U t) i j = ∑ k, V₀ k i * U t k j := by
      rw [Matrix.mul_apply]
      rfl
    have h6 : (V.transpose * B * U t) i j = ∑ k, (V.transpose * B) i k * U t k j :=
      Matrix.mul_apply
    rw [h5, h6, hij] at h4
    show ∑ k, (V.transpose * B) i k * U t k j =
      slope (μ (π j)) 0 t * ∑ k, V₀ k i * U t k j
    rw [slope_def_field, sub_zero]
    field_simp
    linear_combination h4
  have hr : Tendsto (fun t => slope (μ (π j)) 0 t * ∑ k, V₀ k i * U t k j) 𝒰
      (𝓝 (deriv (μ (π j)) 0 * (1 : Matrix ι ι ℝ) i j)) := (hslope (π j)).mul hG
  rw [tendsto_nhds_unique_of_eventuallyEq hBt hr hid, Matrix.one_apply]
  split_ifs <;> simp

end XXZ.Pencil
