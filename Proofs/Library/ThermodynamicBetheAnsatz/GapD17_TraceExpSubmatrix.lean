import AnnalsGibbs.ClaudeTBAGapD3
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
The partition function of a chain with free ends that is cut into two parts (01_statement.tex, l. 19-26).

The exponent of (1.2) for m+n sites is the sum of the exponents of the two parts and of the bond at the cut.  The trace of the
exponential of X⊗1 + 1⊗Y is the product of the two traces, and the bond changes log Z by at most 2|b|(1+|Δ|/2).  Hence
|log Z_{m+n} - log Z_m - log Z_n| ≤ 2|b|(1+|Δ|/2) for all m, n ≥ 0.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Filter Set
open scoped Topology Real Matrix Kronecker

namespace XXZ.AnnalsGibbs.TBA.Chain

/-! ### Two independent parts -/

section Tensor
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The trace of the exponential of a matrix in diagonal form. -/
theorem trace_exp_of {A U : Matrix ι ι ℂ} {l : ι → ℝ} (h1 : Uᴴ * U = 1) (h2 : A = U * Matrix.diagonal (fun i => (l i : ℂ)) * Uᴴ) :
    (NormedSpace.exp A).trace = ((∑ i, Real.exp (l i) : ℝ) : ℂ) := by
  have h4 : U⁻¹ = Uᴴ := Matrix.inv_eq_left_inv h1
  have h5 : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).2 (Matrix.isUnit_det_of_left_inverse h1)
  rw [h2, ← h4, Matrix.exp_conj U _ h5, h4, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.exp_diagonal,
    Matrix.trace_diagonal]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]

/-- **Tr e^{X⊗1 + 1⊗Y} = Tr e^X · Tr e^Y** for Hermitian X and Y. -/
theorem trace_exp_tensor {X : Matrix ι ι ℂ} {Y : Matrix κ κ ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (NormedSpace.exp (X ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ Y)).trace =
      (NormedSpace.exp X).trace * (NormedSpace.exp Y).trace := by
  obtain ⟨U, l, u1, u2, eX, tX⟩ := diag_form hX
  obtain ⟨W, m, w1, w2, eY, tY⟩ := diag_form hY
  have h1 : (U ⊗ₖ W)ᴴ * (U ⊗ₖ W) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, u1, w1, Matrix.one_kronecker_one]
  have h2 : X ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ Y =
      (U ⊗ₖ W) * Matrix.diagonal (fun p : ι × κ => ((l p.1 + m p.2 : ℝ) : ℂ)) * (U ⊗ₖ W)ᴴ := by
    have e : Matrix.diagonal (fun p : ι × κ => ((l p.1 + m p.2 : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => (l i : ℂ)) ⊗ₖ (1 : Matrix κ κ ℂ) +
          (1 : Matrix ι ι ℂ) ⊗ₖ Matrix.diagonal (fun k => (m k : ℂ)) := by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_kronecker_diagonal,
        Matrix.diagonal_add]
      congr 1
      funext p
      push_cast
      ring
    rw [e, Matrix.conjTranspose_kronecker, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, u2, w2, ← eX, ← eY]
  rw [trace_exp_of h1 h2, tX, tY, ← Complex.ofReal_mul]
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Real.exp_add _ _

/-- The trace of the exponential does not change if the basis is renamed. -/
theorem trace_exp_submatrix {X : Matrix ι ι ℂ} (hX : X.IsHermitian) (e : κ ≃ ι) :
    (NormedSpace.exp (X.submatrix e e)).trace = (NormedSpace.exp X).trace := by
  obtain ⟨U, l, u1, u2, eX, tX⟩ := diag_form hX
  have h1 : (U.submatrix e e)ᴴ * U.submatrix e e = 1 := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, u1, Matrix.submatrix_one_equiv]
  have h2 : X.submatrix e e = U.submatrix e e * Matrix.diagonal (fun k => ((l (e k) : ℝ) : ℂ)) * (U.submatrix e e)ᴴ := by
    have e1 : Matrix.diagonal (fun k => ((l (e k) : ℝ) : ℂ)) = (Matrix.diagonal fun i => ((l i : ℝ) : ℂ)).submatrix e e :=
      (Matrix.submatrix_diagonal_equiv (fun i => ((l i : ℝ) : ℂ)) e).symm
    rw [e1, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← eX]
  rw [trace_exp_of h1 h2, tX]
  congr 1
  exact e.sum_comp fun i => Real.exp (l i)

end Tensor

/-! ### The chain cut into two parts -/

section Cut
variable {m n : ℕ}

/-- The operator X on the first m sites of a chain of m+n sites. -/
def lft (n : ℕ) (X : Matrix (Conf m) (Conf m) ℂ) : Matrix (Conf (m+n)) (Conf (m+n)) ℂ :=
  (X ⊗ₖ (1 : Matrix (Conf n) (Conf n) ℂ)).submatrix (Fin.appendEquiv m n).symm (Fin.appendEquiv m n).symm

/-- The operator Y on the last n sites of a chain of m+n sites. -/
def rgt (m : ℕ) (Y : Matrix (Conf n) (Conf n) ℂ) : Matrix (Conf (m+n)) (Conf (m+n)) ℂ :=
  ((1 : Matrix (Conf m) (Conf m) ℂ) ⊗ₖ Y).submatrix (Fin.appendEquiv m n).symm (Fin.appendEquiv m n).symm

theorem lft_apply (X : Matrix (Conf m) (Conf m) ℂ) (σ τ : Conf (m+n)) : lft n X σ τ =
    X (fun i => σ (Fin.castAdd n i)) (fun i => τ (Fin.castAdd n i)) *
      if (fun i => σ (Fin.natAdd m i)) = fun i => τ (Fin.natAdd m i) then 1 else 0 := rfl

theorem rgt_apply (Y : Matrix (Conf n) (Conf n) ℂ) (σ τ : Conf (m+n)) : rgt m Y σ τ =
    (if (fun i => σ (Fin.castAdd n i)) = fun i => τ (Fin.castAdd n i) then 1 else 0) *
      Y (fun i => σ (Fin.natAdd m i)) (fun i => τ (Fin.natAdd m i)) := rfl

theorem lft_mul (X X' : Matrix (Conf m) (Conf m) ℂ) : lft n (X * X') = lft n X * lft n X' := by
  unfold lft
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem rgt_mul (Y Y' : Matrix (Conf n) (Conf n) ℂ) : rgt m (Y * Y') = rgt m Y * rgt m Y' := by
  unfold rgt
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem lft_one : lft n (1 : Matrix (Conf m) (Conf m) ℂ) = 1 := by
  unfold lft; rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem rgt_one : rgt m (1 : Matrix (Conf n) (Conf n) ℂ) = 1 := by
  unfold rgt; rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem lft_add (X X' : Matrix (Conf m) (Conf m) ℂ) : lft n (X + X') = lft n X + lft n X' := by
  unfold lft; rw [Matrix.add_kronecker]; rfl

theorem rgt_add (Y Y' : Matrix (Conf n) (Conf n) ℂ) : rgt m (Y + Y') = rgt m Y + rgt m Y' := by
  unfold rgt; rw [Matrix.kronecker_add]; rfl

theorem lft_smul (a : ℂ) (X : Matrix (Conf m) (Conf m) ℂ) : lft n (a • X) = a • lft n X := by
  unfold lft; rw [Matrix.smul_kronecker]; rfl

theorem rgt_smul (a : ℂ) (Y : Matrix (Conf n) (Conf n) ℂ) : rgt m (a • Y) = a • rgt m Y := by
  unfold rgt; rw [Matrix.kronecker_smul]; rfl

theorem lft_sub (X X' : Matrix (Conf m) (Conf m) ℂ) : lft n (X - X') = lft n X - lft n X' := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℂ X', ← neg_one_smul ℂ (lft n X'), lft_add, lft_smul]

theorem rgt_sub (Y Y' : Matrix (Conf n) (Conf n) ℂ) : rgt m (Y - Y') = rgt m Y - rgt m Y' := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℂ Y', ← neg_one_smul ℂ (rgt m Y'), rgt_add, rgt_smul]

theorem lft_sum {ι : Type*} (s : Finset ι) (X : ι → Matrix (Conf m) (Conf m) ℂ) :
    lft n (∑ i ∈ s, X i) = ∑ i ∈ s, lft n (X i) :=
  map_sum (⟨⟨lft n, by have h := lft_smul (n := n) 0 (0 : Matrix (Conf m) (Conf m) ℂ); rwa [zero_smul, zero_smul] at h⟩,
    lft_add⟩ : Matrix (Conf m) (Conf m) ℂ →+ Matrix (Conf (m+n)) (Conf (m+n)) ℂ) X s

theorem rgt_sum {ι : Type*} (s : Finset ι) (Y : ι → Matrix (Conf n) (Conf n) ℂ) :
    rgt m (∑ i ∈ s, Y i) = ∑ i ∈ s, rgt m (Y i) :=
  map_sum (⟨⟨rgt m, by have h := rgt_smul (m := m) 0 (0 : Matrix (Conf n) (Conf n) ℂ); rwa [zero_smul, zero_smul] at h⟩,
    rgt_add⟩ : Matrix (Conf n) (Conf n) ℂ →+ Matrix (Conf (m+n)) (Conf (m+n)) ℂ) Y s

theorem site_lft (j : Fin m) (M : Matrix Bool Bool ℂ) : site (Fin.castAdd n j) M = lft n (site j M) := by
  ext σ τ
  rw [lft_apply]
  unfold site
  have h : (∀ i : Fin (m+n), i ≠ Fin.castAdd n j → σ i = τ i) ↔
      (∀ i : Fin m, i ≠ j → σ (Fin.castAdd n i) = τ (Fin.castAdd n i)) ∧
        (fun i => σ (Fin.natAdd m i)) = fun i => τ (Fin.natAdd m i) := by
    constructor
    · intro h
      refine ⟨fun i hi => h _ fun e => hi (Fin.castAdd_injective m n e), funext fun i => h _ fun e => ?_⟩
      have := congrArg Fin.val e
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    · rintro ⟨h1, h2⟩ i
      refine Fin.addCases (fun i hi => h1 i fun e => hi (by rw [e])) (fun i _ => congrFun h2 i) i
  by_cases h1 : ∀ i : Fin m, i ≠ j → σ (Fin.castAdd n i) = τ (Fin.castAdd n i) <;>
    by_cases h2 : (fun i => σ (Fin.natAdd m i)) = fun i => τ (Fin.natAdd m i) <;>
    simp only [h, h1, h2, and_true, and_false, true_and, false_and, ite_true, ite_false, mul_one, mul_zero, zero_mul,
      implies_true, not_false_iff]

theorem site_rgt (j : Fin n) (M : Matrix Bool Bool ℂ) : site (Fin.natAdd m j) M = rgt m (site j M) := by
  ext σ τ
  rw [rgt_apply]
  unfold site
  have h : (∀ i : Fin (m+n), i ≠ Fin.natAdd m j → σ i = τ i) ↔
      ((fun i => σ (Fin.castAdd n i)) = fun i => τ (Fin.castAdd n i)) ∧
        ∀ i : Fin n, i ≠ j → σ (Fin.natAdd m i) = τ (Fin.natAdd m i) := by
    constructor
    · intro h
      refine ⟨funext fun i => h _ fun e => ?_, fun i hi => h _ fun e => hi (Fin.natAdd_injective n m e)⟩
      have := congrArg Fin.val e
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    · rintro ⟨h1, h2⟩ i
      refine Fin.addCases (fun i _ => congrFun h1 i) (fun i hi => h2 i fun e => hi (by rw [e])) i
  by_cases h1 : (fun i => σ (Fin.castAdd n i)) = fun i => τ (Fin.castAdd n i) <;>
    by_cases h2 : ∀ i : Fin n, i ≠ j → σ (Fin.natAdd m i) = τ (Fin.natAdd m i) <;>
    simp only [h, h1, h2, and_true, and_false, true_and, false_and, ite_true, ite_false, one_mul, mul_zero, zero_mul,
      implies_true, not_false_iff]

theorem bond_lft (Δ φ : ℝ) (j k : Fin m) : bond Δ φ (Fin.castAdd n j) (Fin.castAdd n k) = lft n (bond Δ φ j k) := by
  unfold bond sp sm sz
  simp only [site_lft, ← lft_mul, ← lft_smul, ← lft_add]
  rw [← lft_one (m := m) (n := n), ← lft_smul, ← lft_sub, ← lft_smul, ← lft_add]

theorem bond_rgt (Δ φ : ℝ) (j k : Fin n) : bond Δ φ (Fin.natAdd m j) (Fin.natAdd m k) = rgt m (bond Δ φ j k) := by
  unfold bond sp sm sz
  simp only [site_rgt, ← rgt_mul, ← rgt_smul, ← rgt_add]
  rw [← rgt_one (m := m) (n := n), ← rgt_smul, ← rgt_sub, ← rgt_smul, ← rgt_add]

theorem num_cut : num (m+n) = lft n (num m) + rgt m (num n) := by
  unfold num sz
  rw [Fin.sum_univ_add, neg_add, ← neg_one_smul ℂ (∑ j : Fin m, _), ← neg_one_smul ℂ (∑ j : Fin n, _),
    ← neg_one_smul ℂ (∑ j : Fin m, site j _), ← neg_one_smul ℂ (∑ j : Fin n, site j _), lft_smul, rgt_smul, lft_sum, rgt_sum]
  simp only [site_lft, site_rgt]

end Cut

/-! ### Free ends -/

/-- The exponent -b𝐇 + z(N - L/2) of a chain of L sites with free ends, L ≥ 0. -/
def freeX (Δ b z : ℝ) (L : ℕ) : Matrix (Conf L) (Conf L) ℂ :=
  ((2*b : ℝ) : ℂ) • ∑ j : Fin L, ∑ k : Fin L, (if (j:ℕ) + 1 = k then bond Δ 0 j k else 0) + (z : ℂ) • num L

/-- log Z_L for free ends. -/
def logZ (Δ b z : ℝ) (L : ℕ) : ℝ := Real.log (NormedSpace.exp (freeX Δ b z L)).trace.re

theorem freeX_herm (Δ b z : ℝ) (L : ℕ) : (freeX Δ b z L).IsHermitian := by
  refine Matrix.IsHermitian.add (smul_herm _ (sum_herm _ fun j _ => sum_herm _ fun k _ => ?_)) (smul_herm _ (num_herm L))
  by_cases h : (j:ℕ) + 1 = k
  · rw [ite_eq_left h]
    exact bond_herm Δ 0 fun e => by rw [e] at h; omega
  · rw [ite_eq_right h]
    exact Matrix.isHermitian_zero

/-- For L = n+2 this is the exponent of (1.2) with J = 1 and without the terms h, h_±. -/
theorem freeX_expo (Δ b z : ℝ) (n : ℕ) : freeX Δ b z (n+2) = expo 1 0 0 0 0 false Δ b z n := by
  have h1 : ∑ j : Fin (n+2), ∑ k : Fin (n+2), (if (j:ℕ) + 1 = k then bond Δ 0 j k else 0) =
      ∑ j : Fin (n+1), bond Δ 0 j.castSucc j.succ := by
    rw [Fin.sum_univ_castSucc]
    have h2 : ∑ k : Fin (n+2), (if ((Fin.last (n+1) : Fin (n+2)) : ℕ) + 1 = k then bond Δ 0 (Fin.last (n+1)) k else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => ite_eq_right (by rw [Fin.val_last]; have := k.2; omega)
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j.succ]
    · exact ite_eq_left (by simp)
    · intro k _ hk
      refine ite_eq_right fun e => hk (Fin.ext ?_)
      rw [Fin.val_succ, ← e, Fin.val_castSucc]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h3 : bdry 1 0 0 Δ 0 false n = 0 := by simp [bdry]
  unfold freeX expo
  rw [h1, bH_split one_ne_zero, h3, add_zero, smul_smul]
  congr 2
  push_cast
  ring

theorem logZ_freeE (Δ b z : ℝ) (n : ℕ) : logZ Δ b z (n+2) / (n+2 : ℕ) = freeE 1 0 0 0 0 false Δ b z n := by
  unfold logZ freeE Zp
  rw [freeX_expo]
  rfl

/-- The bond that crosses the cut after the site m. -/
def cross (Δ : ℝ) (m n : ℕ) : Matrix (Conf (m+n)) (Conf (m+n)) ℂ :=
  ∑ j : Fin m, ∑ k : Fin n, if (j:ℕ) + 1 = m + k then bond Δ 0 (Fin.castAdd n j) (Fin.natAdd m k) else 0

theorem freeX_cut (Δ b z : ℝ) (m n : ℕ) :
    freeX Δ b z (m+n) = lft n (freeX Δ b z m) + rgt m (freeX Δ b z n) + ((2*b : ℝ) : ℂ) • cross Δ m n := by
  have h1 : ∑ j : Fin (m+n), ∑ k : Fin (m+n), (if (j:ℕ) + 1 = k then bond Δ 0 j k else 0) =
      lft n (∑ j : Fin m, ∑ k : Fin m, if (j:ℕ) + 1 = k then bond Δ 0 j k else 0) +
        rgt m (∑ j : Fin n, ∑ k : Fin n, if (j:ℕ) + 1 = k then bond Δ 0 j k else 0) + cross Δ m n := by
    rw [Fin.sum_univ_add, lft_sum, rgt_sum]
    have a1 : ∀ j : Fin m, (∑ k : Fin (m+n), if ((Fin.castAdd n j : Fin (m+n)) : ℕ) + 1 = k then
        bond Δ 0 (Fin.castAdd n j) k else 0) = lft n (∑ k : Fin m, if (j:ℕ) + 1 = k then bond Δ 0 j k else 0) +
          ∑ k : Fin n, if (j:ℕ) + 1 = m + k then bond Δ 0 (Fin.castAdd n j) (Fin.natAdd m k) else 0 := fun j => by
      rw [Fin.sum_univ_add, lft_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fin.val_castAdd, Fin.val_castAdd, bond_lft]
      split_ifs
      · rfl
      · unfold lft; rw [Matrix.zero_kronecker]; rfl
    have a2 : ∀ j : Fin n, (∑ k : Fin (m+n), if ((Fin.natAdd m j : Fin (m+n)) : ℕ) + 1 = k then
        bond Δ 0 (Fin.natAdd m j) k else 0) = rgt m (∑ k : Fin n, if (j:ℕ) + 1 = k then bond Δ 0 j k else 0) := fun j => by
      rw [Fin.sum_univ_add, rgt_sum, Finset.sum_eq_zero fun k _ => ite_eq_right ?_, zero_add]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Fin.val_natAdd, Fin.val_natAdd, bond_rgt]
        by_cases h : (j:ℕ) + 1 = k
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)]
          unfold rgt; rw [Matrix.kronecker_zero]; rfl
      · rw [Fin.val_natAdd, Fin.val_castAdd]
        have := k.2
        omega
    rw [Finset.sum_congr rfl fun j _ => a1 j, Finset.sum_congr rfl fun j _ => a2 j, Finset.sum_add_distrib]
    unfold cross
    abel
  unfold freeX
  rw [h1, num_cut, lft_add, rgt_add, lft_smul, lft_smul, rgt_smul, rgt_smul, smul_add, smul_add, smul_add]
  abel

theorem rc_cross (Δ : ℝ) (m n : ℕ) : RC (cb Δ) (cross Δ m n) := by
  have hc := cb_nonneg Δ
  have h1 : ∀ (j : Fin m) (k : Fin n), RC (if (j:ℕ) + 1 = m + k then cb Δ else 0)
      (if (j:ℕ) + 1 = m + k then bond Δ 0 (Fin.castAdd n j) (Fin.natAdd m k) else 0) := fun j k => by
    split_ifs
    · exact rc_bond Δ 0 _ _
    · exact RC.zero
  refine (RC.sum _ fun j _ => RC.sum _ fun k _ => h1 j k).mono ?_
  have h2 : ∀ j : Fin m, ∑ k : Fin n, (if (j:ℕ) + 1 = m + k then cb Δ else 0) ≤ if (j:ℕ) + 1 = m then cb Δ else 0 := fun j => by
    by_cases h : (j:ℕ) + 1 = m
    · rw [ite_eq_left h]
      rcases n with _ | n
      · simpa using hc
      · rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun k _ => ite_eq_right ?_, add_zero]
        · split_ifs
          · exact le_rfl
          · exact hc
        · rw [Fin.val_succ]
          omega
    · rw [ite_eq_right h]
      refine (Finset.sum_eq_zero fun k _ => ite_eq_right ?_).le
      have := j.2
      omega
  refine (Finset.sum_le_sum fun j _ => h2 j).trans ?_
  rcases m with _ | m
  · simpa using hc
  · rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero fun k _ => ite_eq_right ?_, zero_add]
    · split_ifs
      · exact le_rfl
      · exact hc
    · rw [Fin.val_castSucc]
      have := k.2
      omega

/-- **log Z_L is additive up to a bounded error** for free ends: |log Z_{m+n} - log Z_m - log Z_n| ≤ 2|b|(1 + |Δ|/2). -/
theorem logZ_cut (Δ b z : ℝ) (m n : ℕ) : |logZ Δ b z (m+n) - (logZ Δ b z m + logZ Δ b z n)| ≤ 2 * |b| * cb Δ := by
  have hm := freeX_herm Δ b z m
  have hn := freeX_herm Δ b z n
  have hK : (freeX Δ b z m ⊗ₖ (1 : Matrix (Conf n) (Conf n) ℂ) +
      (1 : Matrix (Conf m) (Conf m) ℂ) ⊗ₖ freeX Δ b z n).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, hm.eq, hn.eq,
      Matrix.conjTranspose_one, Matrix.conjTranspose_one]
  have e0 : lft n (freeX Δ b z m) + rgt m (freeX Δ b z n) = (freeX Δ b z m ⊗ₖ (1 : Matrix (Conf n) (Conf n) ℂ) +
      (1 : Matrix (Conf m) (Conf m) ℂ) ⊗ₖ freeX Δ b z n).submatrix (Fin.appendEquiv m n).symm (Fin.appendEquiv m n).symm := rfl
  have hB : (lft n (freeX Δ b z m) + rgt m (freeX Δ b z n)).IsHermitian := by rw [e0]; exact hK.submatrix _
  have e1 : (NormedSpace.exp (lft n (freeX Δ b z m) + rgt m (freeX Δ b z n))).trace.re =
      (NormedSpace.exp (freeX Δ b z m)).trace.re * (NormedSpace.exp (freeX Δ b z n)).trace.re := by
    rw [e0, trace_exp_submatrix hK, trace_exp_tensor hm hn]
    obtain ⟨-, l, -, -, -, h1⟩ := diag_form hm
    obtain ⟨-, l', -, -, -, h2⟩ := diag_form hn
    rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re]
  have h := log_trace_exp (freeX_herm Δ b z (m+n)) hB (c := 2 * |b| * cb Δ) fun v => by
    rw [freeX_cut, add_sub_cancel_left]
    have h2 := ((rc_cross Δ m n).smul ((2*b : ℝ) : ℂ)).quad v
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two] at h2
  rw [e1, Real.log_mul (trace_exp_pos hm).ne' (trace_exp_pos hn).ne'] at h
  exact h

#print axioms trace_exp_tensor
#print axioms freeX_expo
#print axioms freeX_cut
#print axioms logZ_cut

end XXZ.AnnalsGibbs.TBA.Chain
end
