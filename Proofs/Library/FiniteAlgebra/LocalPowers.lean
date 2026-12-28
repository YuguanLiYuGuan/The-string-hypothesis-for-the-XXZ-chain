import XXZ.PhaseThreeLocalSupport
import XXZ.PhaseThreeIntegerOverlap

/-! Equation (3) of step61_fixed.md and its application to scalar moments.
The compression is the principal submatrix indexed by the retained words.
We use its real orthonormal eigenbasis to obtain the scalar identity used
in the Chebyshev bound. -/

noncomputable section
open Matrix Finset
namespace XXZ.Step61.Fixed
open Step33 Step34

variable {n : ℕ} {μ Δ : ℝ}

abbrev Kept (n : ℕ) := {s : Word n // retained s}

def restrictWord (e : Word n → ℝ) (s : Kept n) := e s.val

def compressed (n : ℕ) (μ Δ : ℝ) : Matrix (Kept n) (Kept n) ℝ :=
  (chain n μ Δ).submatrix Subtype.val Subtype.val

private theorem sum_kept (f : Word n → ℝ) (hf : ∀ s, f s ≠ 0 → retained s) :
    ∑ s, f s = ∑ s : Kept n, f s.val := by
  rw [← sum_filter_of_ne (p := retained) (fun s _ => hf s)]
  exact sum_subtype _ (by simp) f

theorem restricted_powers {e : Word n → ℝ} (he : ∀ s, e s ≠ 0 → initial s)
    {l : ℕ} (hl : l ≤ m n) :
    restrictWord (chain n μ Δ ^ l *ᵥ e) = compressed n μ Δ ^ l *ᵥ restrictWord e := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hl' : l ≤ m n := by omega
    rw [pow_succ', pow_succ' (compressed n μ Δ), ← mulVec_mulVec, ← mulVec_mulVec,
      ← ih hl']
    funext s
    exact sum_kept (fun t => chain n μ Δ s.val t * (chain n μ Δ ^ l *ᵥ e) t)
      (fun _ h => retained_of_ne he hl' (right_ne_zero_of_mul h))

/-- Equation (3), extended by zero off the compressed space. -/
theorem powers_eq {e : Word n → ℝ} (he : ∀ s, e s ≠ 0 → initial s)
    {l : ℕ} (hl : l ≤ m n) :
    chain n μ Δ ^ l *ᵥ e = fun s => if h : retained s then
      (compressed n μ Δ ^ l *ᵥ restrictWord e) ⟨s, h⟩ else 0 := by
  rw [← restricted_powers he hl]
  funext s
  split
  · rfl
  · exact not_not.mp (mt (retained_of_ne he hl) (by assumption))

theorem chain_symm (n : ℕ) (μ Δ : ℝ) : (chain n μ Δ).IsSymm :=
  (((hopping_hermitian n).isSymm).add ((isSymm_diagonal _).smul Δ)).smul μ

theorem compressed_hermitian (n : ℕ) (μ Δ : ℝ) : (compressed n μ Δ).IsHermitian :=
  isHermitian_iff_isSymm.mpr ((chain_symm n μ Δ).submatrix Subtype.val)

def levels (n : ℕ) (μ Δ : ℝ) : Kept n → ℝ :=
  (compressed_hermitian n μ Δ).eigenvalues

/-- Its rows are the orthonormal eigenvectors of the compression. -/
def transform (n : ℕ) (μ Δ : ℝ) : Matrix (Kept n) (Kept n) ℝ :=
  ((compressed_hermitian n μ Δ).eigenvectorUnitary.val)ᵀ

theorem transform_orthogonal (n : ℕ) (μ Δ : ℝ) :
    (transform n μ Δ)ᵀ * transform n μ Δ = 1 := by
  unfold transform
  rw [transpose_transpose, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
  exact Unitary.coe_mul_star_self _

theorem transform_eigen (n : ℕ) (μ Δ : ℝ) (i : Kept n) :
    compressed n μ Δ *ᵥ transform n μ Δ i = levels n μ Δ i • transform n μ Δ i :=
  (compressed_hermitian n μ Δ).mulVec_eigenvectorBasis i

theorem restricted_norm_le (v : Word n → ℝ) :
    ∑ i, (coefficient (transform n μ Δ) (restrictWord v) i) ^ 2 ≤ ∑ s, v s ^ 2 := by
  rw [coefficient_sq _ (transform_orthogonal n μ Δ)]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun s => v s ^ 2)
    (filter_subset retained univ) (fun _ _ _ => sq_nonneg _))
  exact (sum_subtype (univ.filter retained) (p := retained) (by simp) (fun s => v s ^ 2)).symm.le

private theorem eigen_moment {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) {v : ι → ℝ} {x : ℝ} (hv : A *ᵥ v = x • v) (e : ι → ℝ) (l : ℕ) :
    v ⬝ᵥ (A ^ l *ᵥ e) = x ^ l * (v ⬝ᵥ e) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ', ← mulVec_mulVec, hA.dotProduct_mulVec_comm, hv, dotProduct_smul,
      dotProduct_comm _ v, ih, smul_eq_mul, pow_succ']
    ring

/-- For every real eigenpair of the full matrix, the scalar identity
in `overlap_le` follows from support of the input in the prescribed words. -/
theorem chain_moments {e : Word n → ℝ} (he : ∀ s, e s ≠ 0 → initial s)
    {v : Word n → ℝ} {x : ℝ} (hv : chain n μ Δ *ᵥ v = x • v)
    {l : ℕ} (hl : l ≤ m n) :
    x ^ l * (v ⬝ᵥ e) =
      ∑ i, levels n μ Δ i ^ l * coefficient (transform n μ Δ) (restrictWord e) i *
        coefficient (transform n μ Δ) (restrictWord v) i := by
  let U := transform n μ Δ
  let u := compressed n μ Δ ^ l *ᵥ restrictWord e
  have hs : v ⬝ᵥ (chain n μ Δ ^ l *ᵥ e) = restrictWord v ⬝ᵥ u := by
    unfold u
    rw [← restricted_powers he hl]
    exact sum_kept (fun t => v t * (chain n μ Δ ^ l *ᵥ e) t)
      (fun _ h => retained_of_ne he hl (right_ne_zero_of_mul h))
  have hd : restrictWord v ⬝ᵥ u = (U *ᵥ u) ⬝ᵥ (U *ᵥ restrictWord v) := by
    rw [← Matrix.dotProduct_transpose_mulVec U (restrictWord v) (U *ᵥ u),
      Matrix.mulVec_mulVec u Uᵀ U,
      show Uᵀ * U = 1 from transform_orthogonal _ _ _, one_mulVec]
  rw [← eigen_moment (chain_symm n μ Δ) hv e l, hs, hd]
  apply sum_congr rfl
  intro i _
  exact congrArg (fun a => a * (U *ᵥ restrictWord v) i)
    (eigen_moment (compressed_hermitian n μ Δ).isSymm (transform_eigen n μ Δ i)
      (restrictWord e) l)

end XXZ.Step61.Fixed
