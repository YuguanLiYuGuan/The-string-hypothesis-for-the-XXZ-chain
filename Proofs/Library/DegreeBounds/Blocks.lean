import Mathlib
import XXZ.Step37Defs
import XXZ.Step37Order
import XXZ.Step37Gram
import XXZ.Step37Commutant

/-! Step 37, module Blocks. The trace determinant of a saturated order factorizes over symmetry
blocks (manuscript v3, section 11).

* `blockOrder O e`: the block of the order `O` cut out by the idempotent `e`, that is the
  elements `B` of `O` with `e * B = B`; `mem_blockOrder`.
* `traceGram_blocks`: if orthogonal idempotents `e b` with sum `1` lie in a commutative saturated
  order of symmetric matrices, then the degree of the trace determinant of the order is the sum
  of the degrees of the trace determinants of its blocks.
* `const_mem_orderOf`: a symmetric polynomial matrix that commutes with pairwise commuting
  symmetric generators of an algebra of full rank lies in the saturated order of that algebra.

Auxiliary declarations carry the prefix `blk2_`. Among them: `blk2_det_blockDiagonal'` (the
determinant of a block diagonal matrix whose blocks have different sizes), `blk2_mul_eq_zero`
(products of elements of different blocks vanish), `blk2_basis` (the basis of the order formed
by bases of the blocks) with `blk2_basis_coe`, `blk2_traceGram_basis` (its trace determinant is
the product of the trace determinants of the blocks) and `blk2_traceGram_block_ne_zero`. -/
noncomputable section
open Finset Real Polynomial
namespace XXZ.Step37

/-! ### The determinant of a block diagonal matrix -/

/-- The determinant of a block diagonal matrix, with blocks of arbitrary sizes, is the product of
the determinants of the blocks. -/
theorem blk2_det_blockDiagonal' {o : Type*} [Fintype o] [DecidableEq o] {R : Type*} [CommRing R]
    {m' : o → Type*} [∀ k, Fintype (m' k)] [∀ k, DecidableEq (m' k)]
    (d : ∀ k, Matrix (m' k) (m' k) R) :
    (Matrix.blockDiagonal' d).det = ∏ k, (d k).det := by
  let _ : LinearOrder o := LinearOrder.lift' (Fintype.equivFin o) (Fintype.equivFin o).injective
  rw [(Matrix.blockTriangular_blockDiagonal' d).det_fintype]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h : (Matrix.blockDiagonal' d).toSquareBlock Sigma.fst k
      = (d k).submatrix (Equiv.sigmaSubtype k) (Equiv.sigmaSubtype k) := by
    ext ⟨⟨k1, i⟩, hi⟩ ⟨⟨k2, j⟩, hj⟩
    cases hi
    cases hj
    rw [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.submatrix_apply]
    exact Matrix.blockDiagonal'_apply_eq d _ i j
  rw [h, Matrix.det_submatrix_equiv_self]

/-! ### Blocks of an order -/

/-- The block of the order `O` cut out by the idempotent `e`: the elements `B` of `O` with
`e * B = B`. -/
def blockOrder {ι : Type*} [Fintype ι] [DecidableEq ι] (O : Submodule ℚ[X] (Matrix ι ι ℚ[X]))
    (e : Matrix ι ι ℚ[X]) : Submodule ℚ[X] (Matrix ι ι ℚ[X]) where
  carrier := {B | B ∈ O ∧ e * B = B}
  add_mem' := by
    rintro B B' ⟨hB, hB2⟩ ⟨hB', hB2'⟩
    exact ⟨O.add_mem hB hB', by rw [Matrix.mul_add, hB2, hB2']⟩
  zero_mem' := ⟨O.zero_mem, Matrix.mul_zero e⟩
  smul_mem' := by
    rintro q B ⟨hB, hB2⟩
    exact ⟨O.smul_mem q hB, by rw [Matrix.mul_smul, hB2]⟩

/-- Membership in a block. -/
theorem mem_blockOrder {ι : Type*} [Fintype ι] [DecidableEq ι] (O : Submodule ℚ[X] (Matrix ι ι ℚ[X]))
    (e B : Matrix ι ι ℚ[X]) : B ∈ blockOrder O e ↔ B ∈ O ∧ e * B = B :=
  Iff.rfl

section blocks
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The elements of a block lie in the order. -/
theorem blk2_coe_mem (O : Submodule ℚ[X] (Matrix ι ι ℚ[X])) (e : Matrix ι ι ℚ[X])
    (Y : blockOrder O e) : (Y : Matrix ι ι ℚ[X]) ∈ O :=
  ((mem_blockOrder O e _).mp Y.2).1

/-- The idempotent fixes the elements of its block. -/
theorem blk2_mul_coe (O : Submodule ℚ[X] (Matrix ι ι ℚ[X])) (e : Matrix ι ι ℚ[X])
    (Y : blockOrder O e) : e * (Y : Matrix ι ι ℚ[X]) = Y :=
  ((mem_blockOrder O e _).mp Y.2).2

/-- An idempotent orthogonal to `e b'` annihilates the block of `e b'`. -/
theorem blk2_mul_eq_zero_of_ne {β : Type*} (O : Submodule ℚ[X] (Matrix ι ι ℚ[X]))
    (e : β → Matrix ι ι ℚ[X]) (horth : ∀ b b', b ≠ b' → e b * e b' = 0) {b b' : β} (h : b ≠ b')
    {Y : Matrix ι ι ℚ[X]} (hY : Y ∈ blockOrder O (e b')) : e b * Y = 0 := by
  rw [← ((mem_blockOrder O (e b') Y).mp hY).2, ← Matrix.mul_assoc, horth b b' h, Matrix.zero_mul]

/-- The product of two elements of different blocks of a commutative order vanishes. -/
theorem blk2_mul_eq_zero {β : Type*} (A : Subalgebra (RatFunc ℚ) (Matrix ι ι (RatFunc ℚ)))
    (hcomm : ∀ B ∈ orderOf A, ∀ B' ∈ orderOf A, B * B' = B' * B)
    (e : β → Matrix ι ι ℚ[X]) (he : ∀ b, e b ∈ orderOf A)
    (horth : ∀ b b', b ≠ b' → e b * e b' = 0) {b b' : β} (h : b ≠ b')
    {Y Y' : Matrix ι ι ℚ[X]} (hY : Y ∈ blockOrder (orderOf A) (e b))
    (hY' : Y' ∈ blockOrder (orderOf A) (e b')) : Y * Y' = 0 := by
  have hY1 := ((mem_blockOrder (orderOf A) (e b) Y).mp hY).1
  have hY2' := ((mem_blockOrder (orderOf A) (e b') Y').mp hY').2
  calc Y * Y' = Y * (e b' * Y') := by rw [hY2']
    _ = (Y * e b') * Y' := (Matrix.mul_assoc _ _ _).symm
    _ = (e b' * Y) * Y' := by rw [hcomm Y hY1 (e b') (he b')]
    _ = 0 := by
      rw [blk2_mul_eq_zero_of_ne (orderOf A) e horth (Ne.symm h) hY, Matrix.zero_mul]

/-- The union of bases of the blocks, as a family of elements of the order. -/
def blk2_family {β : Type*} (O : Submodule ℚ[X] (Matrix ι ι ℚ[X])) (e : β → Matrix ι ι ℚ[X])
    {κb : β → Type*} (cb : ∀ b, Module.Basis (κb b) ℚ[X] (blockOrder O (e b)))
    (x : Σ b, κb b) : O :=
  ⟨((cb x.1 x.2 : blockOrder O (e x.1)) : Matrix ι ι ℚ[X]), blk2_coe_mem O (e x.1) (cb x.1 x.2)⟩

theorem blk2_family_coe {β : Type*} (O : Submodule ℚ[X] (Matrix ι ι ℚ[X]))
    (e : β → Matrix ι ι ℚ[X]) {κb : β → Type*}
    (cb : ∀ b, Module.Basis (κb b) ℚ[X] (blockOrder O (e b))) (x : Σ b, κb b) :
    ((blk2_family O e cb x : O) : Matrix ι ι ℚ[X])
      = ((cb x.1 x.2 : blockOrder O (e x.1)) : Matrix ι ι ℚ[X]) :=
  rfl

/-- The union of bases of the blocks of orthogonal idempotents is linearly independent. -/
theorem blk2_family_linearIndependent {β : Type*} [Fintype β]
    (O : Submodule ℚ[X] (Matrix ι ι ℚ[X])) (e : β → Matrix ι ι ℚ[X])
    (horth : ∀ b b', b ≠ b' → e b * e b' = 0)
    {κb : β → Type*} [∀ b, Fintype (κb b)]
    (cb : ∀ b, Module.Basis (κb b) ℚ[X] (blockOrder O (e b))) :
    LinearIndependent ℚ[X] (blk2_family O e cb) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg x
  obtain ⟨b0, i0⟩ := x
  -- the relation, as an identity of matrices
  have h1 : ∑ b, ∑ i, g ⟨b, i⟩ • ((cb b i : blockOrder O (e b)) : Matrix ι ι ℚ[X]) = 0 := by
    have h := congrArg (fun Y : O => (Y : Matrix ι ι ℚ[X])) hg
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, blk2_family_coe] at h
    rw [Fintype.sum_sigma] at h
    exact h
  -- multiplied by the idempotent `e b0`, only the block `b0` remains
  have h2 : ∑ i, g ⟨b0, i⟩ • ((cb b0 i : blockOrder O (e b0)) : Matrix ι ι ℚ[X]) = 0 := by
    have h := congrArg (fun Y : Matrix ι ι ℚ[X] => e b0 * Y) h1
    simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.mul_zero] at h
    have h3 : ∀ b ∈ (Finset.univ : Finset β), b ≠ b0 →
        ∑ i, g ⟨b, i⟩ • (e b0 * ((cb b i : blockOrder O (e b)) : Matrix ι ι ℚ[X])) = 0 := by
      intro b _ hb
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [blk2_mul_eq_zero_of_ne O e horth (Ne.symm hb) (cb b i).2, smul_zero]
    have h4 := Finset.sum_eq_single b0 h3 (fun hb0 => absurd (Finset.mem_univ b0) hb0)
    rw [h4] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [blk2_mul_coe]
  have h5 : ∑ i, g ⟨b0, i⟩ • cb b0 i = 0 := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] using h2
  exact Fintype.linearIndependent_iff.mp (cb b0).linearIndependent (fun i => g ⟨b0, i⟩) h5 i0

/-- The union of bases of the blocks of idempotents of the order with sum `1` spans the order. -/
theorem blk2_family_span {β : Type*} [Fintype β]
    (A : Subalgebra (RatFunc ℚ) (Matrix ι ι (RatFunc ℚ)))
    (e : β → Matrix ι ι ℚ[X]) (he : ∀ b, e b ∈ orderOf A) (hidem : ∀ b, e b * e b = e b)
    (hsum : ∑ b, e b = 1)
    {κb : β → Type*} [∀ b, Fintype (κb b)]
    (cb : ∀ b, Module.Basis (κb b) ℚ[X] (blockOrder (orderOf A) (e b))) :
    ⊤ ≤ Submodule.span ℚ[X] (Set.range (blk2_family (orderOf A) e cb)) := by
  rintro ⟨B, hB⟩ -
  -- the components of `B` in the blocks
  have hmem : ∀ b, e b * B ∈ blockOrder (orderOf A) (e b) := fun b =>
    (mem_blockOrder (orderOf A) (e b) (e b * B)).mpr
      ⟨mul_mem_orderOf A (he b) hB, by rw [← Matrix.mul_assoc, hidem b]⟩
  have hb : ∀ b, e b * B = ∑ i, (cb b).repr ⟨e b * B, hmem b⟩ i •
      ((cb b i : blockOrder (orderOf A) (e b)) : Matrix ι ι ℚ[X]) := by
    intro b
    have h := congrArg (fun Y : blockOrder (orderOf A) (e b) => (Y : Matrix ι ι ℚ[X]))
      ((cb b).sum_repr ⟨e b * B, hmem b⟩)
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using h.symm
  have hdec : (⟨B, hB⟩ : orderOf A) = ∑ b, ∑ i, (cb b).repr ⟨e b * B, hmem b⟩ i •
      blk2_family (orderOf A) e cb ⟨b, i⟩ := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul, blk2_family_coe]
    calc B = ∑ b, e b * B := by rw [← Matrix.sum_mul, hsum, Matrix.one_mul]
      _ = _ := Finset.sum_congr rfl fun b _ => hb b
  rw [hdec]
  exact Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨b, i⟩, rfl⟩)

/-- The basis of the order formed by bases of the blocks of a complete family of orthogonal
idempotents of the order. -/
def blk2_basis {β : Type*} [Fintype β]
    (A : Subalgebra (RatFunc ℚ) (Matrix ι ι (RatFunc ℚ)))
    (e : β → Matrix ι ι ℚ[X]) (he : ∀ b, e b ∈ orderOf A) (hidem : ∀ b, e b * e b = e b)
    (horth : ∀ b b', b ≠ b' → e b * e b' = 0) (hsum : ∑ b, e b = 1)
    {κb : β → Type*} [∀ b, Fintype (κb b)]
    (cb : ∀ b, Module.Basis (κb b) ℚ[X] (blockOrder (orderOf A) (e b))) :
    Module.Basis (Σ b, κb b) ℚ[X] (orderOf A) :=
  Module.Basis.mk (blk2_family_linearIndependent (orderOf A) e horth cb)
    (blk2_family_span A e he hidem hsum cb)

/-- The elements of `blk2_basis` are the elements of the bases of the blocks. -/
theorem blk2_basis_coe {β : Type*} [Fintype β]
    (A : Subalgebra (RatFunc ℚ) (Matrix ι ι (RatFunc ℚ)))
    (e : β → Matrix ι ι ℚ[X]) (he : ∀ b, e b ∈ orderOf A) (hidem : ∀ b, e b * e b = e b)
    (horth : ∀ b b', b ≠ b' → e b * e b' = 0) (hsum : ∑ b, e b = 1)
    {κb : β → Type*} [∀ b, Fintype (κb b)]
    (cb : ∀ b, Module.Basis (κb b) ℚ[X] (blockOrder (orderOf A) (e b))) (x : Σ b, κb b) :
    ((blk2_basis A e he hidem horth hsum cb x : orderOf A) : Matrix ι ι ℚ[X])
      = ((cb x.1 x.2 : blockOrder (orderOf A) (e x.1)) : Matrix ι ι ℚ[X]) := by
  rw [blk2_basis, Module.Basis.mk_apply, blk2_family_coe]

/-- The trace matrix of the union of bases of the blocks is block diagonal. -/
theorem blk2_traceMatrix {β : Type*} [DecidableEq β]
    (A : Subalgebra (RatFunc ℚ) (Matrix ι ι (RatFunc ℚ)))
    (hcomm : ∀ B ∈ orderOf A, ∀ B' ∈ orderOf A, B * B' = B' * B)
    (e : β → Matrix ι ι ℚ[X]) (he : ∀ b, e b ∈ orderOf A)
    (horth : ∀ b b', b ≠ b' → e b * e b' = 0)
    {κb : β → Type*}
    (cb : ∀ b, Module.Basis (κb b) ℚ[X] (blockOrder (orderOf A) (e b))) :
    (Matrix.of fun x y : Σ b, κb b =>
        (((cb x.1 x.2 : blockOrder (orderOf A) (e x.1)) : Matrix ι ι ℚ[X]) *
          ((cb y.1 y.2 : blockOrder (orderOf A) (e y.1)) : Matrix ι ι ℚ[X])).trace)
      = Matrix.blockDiagonal' fun b => Matrix.of fun i j : κb b =>
          (((cb b i : blockOrder (orderOf A) (e b)) : Matrix ι ι ℚ[X]) *
            ((cb b j : blockOrder (orderOf A) (e b)) : Matrix ι ι ℚ[X])).trace := by
  refine Matrix.ext fun x y => ?_
  obtain ⟨b, i⟩ := x
  obtain ⟨b', j⟩ := y
  by_cases h : b = b'
  · subst h
    rw [Matrix.blockDiagonal'_apply_eq]
    rfl
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h, Matrix.of_apply]
    show (((cb b i : blockOrder (orderOf A) (e b)) : Matrix ι ι ℚ[X]) *
      ((cb b' j : blockOrder (orderOf A) (e b')) : Matrix ι ι ℚ[X])).trace = 0
    rw [blk2_mul_eq_zero A hcomm e he horth h (cb b i).2 (cb b' j).2, Matrix.trace_zero]

/-- The trace determinant of the union of bases of the blocks is the product of the trace
determinants of the blocks. -/
theorem blk2_traceGram_sigma {β : Type*} [Fintype β] [DecidableEq β]
    (A : Subalgebra (RatFunc ℚ) (Matrix ι ι (RatFunc ℚ)))
    (hcomm : ∀ B ∈ orderOf A, ∀ B' ∈ orderOf A, B * B' = B' * B)
    (e : β → Matrix ι ι ℚ[X]) (he : ∀ b, e b ∈ orderOf A)
    (horth : ∀ b b', b ≠ b' → e b * e b' = 0)
    {κb : β → Type*} [∀ b, Fintype (κb b)] [∀ b, DecidableEq (κb b)]
    (cb : ∀ b, Module.Basis (κb b) ℚ[X] (blockOrder (orderOf A) (e b))) :
    (traceGram fun x : Σ b, κb b =>
        ((cb x.1 x.2 : blockOrder (orderOf A) (e x.1)) : Matrix ι ι ℚ[X]))
      = ∏ b, traceGram fun i : κb b =>
          ((cb b i : blockOrder (orderOf A) (e b)) : Matrix ι ι ℚ[X]) := by
  have h := congrArg Matrix.det (blk2_traceMatrix A hcomm e he horth cb)
  rw [blk2_det_blockDiagonal'] at h
  exact h

/-- The trace determinant of `blk2_basis` is the product of the trace determinants of the
blocks. -/
theorem blk2_traceGram_basis {β : Type*} [Fintype β] [DecidableEq β]
    (A : Subalgebra (RatFunc ℚ) (Matrix ι ι (RatFunc ℚ)))
    (hcomm : ∀ B ∈ orderOf A, ∀ B' ∈ orderOf A, B * B' = B' * B)
    (e : β → Matrix ι ι ℚ[X]) (he : ∀ b, e b ∈ orderOf A) (hidem : ∀ b, e b * e b = e b)
    (horth : ∀ b b', b ≠ b' → e b * e b' = 0) (hsum : ∑ b, e b = 1)
    {κb : β → Type*} [∀ b, Fintype (κb b)] [∀ b, DecidableEq (κb b)]
    (cb : ∀ b, Module.Basis (κb b) ℚ[X] (blockOrder (orderOf A) (e b))) :
    (traceGram fun x : Σ b, κb b =>
        ((blk2_basis A e he hidem horth hsum cb x : orderOf A) : Matrix ι ι ℚ[X]))
      = ∏ b, traceGram fun i : κb b =>
          ((cb b i : blockOrder (orderOf A) (e b)) : Matrix ι ι ℚ[X]) := by
  have h2 : (fun x : Σ b, κb b =>
        ((blk2_basis A e he hidem horth hsum cb x : orderOf A) : Matrix ι ι ℚ[X]))
      = fun x : Σ b, κb b =>
        ((cb x.1 x.2 : blockOrder (orderOf A) (e x.1)) : Matrix ι ι ℚ[X]) :=
    funext fun x => blk2_basis_coe A e he hidem horth hsum cb x
  rw [h2]
  exact blk2_traceGram_sigma A hcomm e he horth cb

/-- The trace determinant of a basis of a block is not the zero polynomial. -/
theorem blk2_traceGram_block_ne_zero {β : Type*} [Fintype β] [DecidableEq β]
    (A : Subalgebra (RatFunc ℚ) (Matrix ι ι (RatFunc ℚ)))
    (hcomm : ∀ B ∈ orderOf A, ∀ B' ∈ orderOf A, B * B' = B' * B)
    (hsym : ∀ B ∈ orderOf A, B.transpose = B)
    (e : β → Matrix ι ι ℚ[X]) (he : ∀ b, e b ∈ orderOf A) (hidem : ∀ b, e b * e b = e b)
    (horth : ∀ b b', b ≠ b' → e b * e b' = 0) (hsum : ∑ b, e b = 1)
    {κb : β → Type*} [∀ b, Fintype (κb b)] [∀ b, DecidableEq (κb b)]
    (cb : ∀ b, Module.Basis (κb b) ℚ[X] (blockOrder (orderOf A) (e b))) (b : β) :
    (traceGram fun i : κb b =>
      ((cb b i : blockOrder (orderOf A) (e b)) : Matrix ι ι ℚ[X])) ≠ 0 := by
  have h3 := traceGram_eval_zero_ne A (blk2_basis A e he hidem horth hsum cb) hsym
  rw [blk2_traceGram_basis A hcomm e he hidem horth hsum cb] at h3
  have h4 : (∏ b, traceGram fun i : κb b =>
      ((cb b i : blockOrder (orderOf A) (e b)) : Matrix ι ι ℚ[X])) ≠ 0 := by
    intro h0
    apply h3
    rw [h0, eval_zero]
  exact Finset.prod_ne_zero_iff.mp h4 b (Finset.mem_univ b)

end blocks

/-! ### The main statements -/

/-- The degree of the trace determinant of a commutative saturated order of symmetric matrices
is the sum of the degrees of the trace determinants of its blocks, for a complete family of
orthogonal idempotents lying in the order. -/
theorem traceGram_blocks {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    (A : Subalgebra (RatFunc ℚ) (Matrix ι ι (RatFunc ℚ)))
    (hcomm : ∀ B ∈ orderOf A, ∀ B' ∈ orderOf A, B * B' = B' * B)
    (hsym : ∀ B ∈ orderOf A, B.transpose = B)
    (e : β → Matrix ι ι ℚ[X]) (he : ∀ b, e b ∈ orderOf A) (hidem : ∀ b, e b * e b = e b)
    (horth : ∀ b b', b ≠ b' → e b * e b' = 0) (hsum : ∑ b, e b = 1)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Module.Basis κ ℚ[X] (orderOf A))
    {κb : β → Type*} [∀ b, Fintype (κb b)] [∀ b, DecidableEq (κb b)]
    (cb : ∀ b, Module.Basis (κb b) ℚ[X] (blockOrder (orderOf A) (e b))) :
    (traceGram fun i => ((c i : orderOf A) : Matrix ι ι ℚ[X])).natDegree
      = ∑ b, (traceGram fun i => ((cb b i : blockOrder (orderOf A) (e b)) : Matrix ι ι ℚ[X])).natDegree := by
  have h1 := traceGram_natDegree_basis A c (blk2_basis A e he hidem horth hsum cb)
  rw [blk2_traceGram_basis A hcomm e he hidem horth hsum cb] at h1
  rw [h1]
  exact Polynomial.natDegree_prod _ _ fun b _ =>
    blk2_traceGram_block_ne_zero A hcomm hsym e he hidem horth hsum cb b

/-- A symmetric polynomial matrix that commutes with pairwise commuting symmetric generators of
an algebra of full rank lies in the saturated order of that algebra. -/
theorem const_mem_orderOf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Set (Matrix ι ι (RatFunc ℚ))) (hs : ∀ a ∈ s, ∀ a' ∈ s, a * a' = a' * a)
    (hsym : ∀ a ∈ s, a.transpose = a)
    (hrank : Module.finrank (RatFunc ℚ) (Algebra.adjoin (RatFunc ℚ) s) = Fintype.card ι)
    (E : Matrix ι ι ℚ[X]) (hE : E.transpose = E)
    (hEc : ∀ a ∈ s, E.map (algebraMap ℚ[X] (RatFunc ℚ)) * a = a * E.map (algebraMap ℚ[X] (RatFunc ℚ))) :
    E ∈ orderOf (Algebra.adjoin (RatFunc ℚ) s) := by
  rw [mem_orderOf]
  refine mem_of_commute_of_finrank (Algebra.adjoin (RatFunc ℚ) s)
    (fun a ha => sat_adjoin_transpose s hs hsym ha)
    (fun a ha a' ha' => sat_adjoin_commute s hs ha ha') hrank _ ?_ ?_
  · rw [← Matrix.transpose_map, hE]
  · intro a ha
    exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute ha fun d hd => hEc d hd).eq

end XXZ.Step37
