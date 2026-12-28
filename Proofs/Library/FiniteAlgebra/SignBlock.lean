import XXZ.PhaseThreeSignExtract

/-! With j rows assigned odd parity and the others even parity, the
alternant becomes a product of two minors at the squared nodes. -/
noncomputable section
open Matrix Finset
namespace XXZ.Step61.Fixed.Sign
open Step37
variable {n a b : ℕ}

theorem degree_zero_last (q : Index n a) (i : Fin a) (h : degree q i = 0) :
    i.val + 1 = a := by
  obtain ⟨k,rfl⟩ := (slots q.1).surjective i
  cases k with
  | inl k => rw [degree_odd] at h; omega
  | inr k =>
    rw [degree_even] at h
    have hk : k.val = 0 := by
      by_contra he
      have hlt : (⟨0,by omega⟩ : Fin (a-q.1.val)) < k := by
        change 0 < k.val
        omega
      have ht := (cmp_ord q.2.2).strictMono hlt
      omega
    change q.1.val + k.rev.val + 1 = a
    rw [Fin.val_rev]
    omega

def minor (z : Fin n → ℝ) (U R : Sector n b) : ℝ :=
  ((Matrix.vandermonde z).submatrix (cmp_ord U) (cmp_ord R)).det

theorem minor_unique (z : Fin n → ℝ) (hz : Function.Injective z) (c : Sector n b → ℝ)
    (h : ∀ U, ∑ R, c R * minor z U R = 0) (R : Sector n b) : c R = 0 := by
  let V := Matrix.vandermonde z
  have hv : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hz
  have hi : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hv)
  exact cmp_eq_zero_of_left_inverse (minor z)
    (fun S T => (V⁻¹.submatrix (cmp_ord S) (cmp_ord T)).det) (cmp_compound_inv hi) c h R

def join (j : Fin (a+1)) (U : Sector n j.val) (g : Fin (n-j.val) → Fin n)
    (V : Sector (n-j.val) (a-j.val)) (i : Fin a) : Fin n :=
  Sum.elim (cmp_ord U) (g ∘ cmp_ord V) ((slots j).symm i)

theorem join_inj (j : Fin (a+1)) (U : Sector n j.val) {g : Fin (n-j.val) → Fin n}
    (hg : Function.Injective g) (hn : ∀ i, g i ∉ U.val) (V : Sector (n-j.val) (a-j.val)) :
    Function.Injective (join j U g V) := by
  intro i k
  obtain ⟨u,rfl⟩ := (slots j).surjective i
  obtain ⟨v,rfl⟩ := (slots j).surjective k
  cases u with
  | inl u =>
    cases v with
    | inl v =>
      simp only [join, Equiv.symm_apply_apply, Sum.elim_inl]
      exact fun e => by rw [(cmp_ord U).injective e]
    | inr v =>
      simp only [join, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
      exact fun e => (hn _ (e ▸ cmp_ord_mem U u)).elim
  | inr u =>
    cases v with
    | inl v =>
      simp only [join, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
      exact fun e => (hn _ (e.symm ▸ cmp_ord_mem U v)).elim
    | inr v =>
      simp only [join, Equiv.symm_apply_apply, Sum.elim_inr, Function.comp_apply]
      exact fun e => by rw [(cmp_ord V).injective (hg e)]

theorem block_factor (y : Fin n → ℝ) (j : Fin (a+1)) (U R : Sector n j.val)
    (g : Fin (n-j.val) → Fin n) (V S : Sector (n-j.val) (a-j.val)) :
    (block (y ∘ join j U g V) j ⟨j,R,S⟩).det =
      ((∏ i, y (cmp_ord U i)) * minor (fun i => y i ^ 2) U R) *
        minor (fun i => y (g i) ^ 2) V S := by
  let A := (Matrix.vandermonde (fun i => y i ^ 2)).submatrix (cmp_ord U) (cmp_ord R)
  let D := (Matrix.vandermonde (fun i => y (g i) ^ 2)).submatrix (cmp_ord V) (cmp_ord S)
  let P := Matrix.of fun i k => y (cmp_ord U i) * A i k
  let q : Index n a := ⟨j,R,S⟩
  have ho (k : Fin j.val) : degree q (slots j (.inl k)) = 2 * (cmp_ord R k).val + 1 :=
    degree_odd q k
  have he (k : Fin (a-j.val)) : degree q (slots j (.inr k)) = 2 * (cmp_ord S k).val :=
    degree_even q k
  have hb : (block (y ∘ join j U g V) j q).submatrix (slots j) (slots j) =
      Matrix.fromBlocks P 0 0 D := by
    ext i k
    cases i <;> cases k <;>
      simp [block, show q.1 = j from rfl, join, P, A, D, ho, he,
        Matrix.vandermonde_apply, pow_add, pow_mul, mul_comm]
  change (block (y ∘ join j U g V) j q).det = _
  rw [← Matrix.det_submatrix_equiv_self (slots j), hb, Matrix.det_fromBlocks_zero₂₁]
  exact congrArg (· * D.det) (Matrix.det_mul_column (fun i => y (cmp_ord U i)) A)

end XXZ.Step61.Fixed.Sign
