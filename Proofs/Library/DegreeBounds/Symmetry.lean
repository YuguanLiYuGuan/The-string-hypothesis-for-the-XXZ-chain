import Mathlib
import XXZ.Step37Defs
import XXZ.Step37Order
import XXZ.Step37Gram
import XXZ.Step37Commutant
import XXZ.Step37Blocks
import XXZ.Step37Flip
import XXZ.Step37TransferPoly
import XXZ.Step37RealBasis

/-! Step 37, module Symmetry. The degree `M` of the trace determinant of the saturated order
and the degrees of its symmetry blocks (manuscript v3, section 11).

* `mem_order_of_commute`: under the two finite-chain hypotheses, a symmetric polynomial matrix
  that commutes with the coefficient matrices of the transfer matrix lies in the saturated order.
* `M_eq_sum_blocks`: for a complete family of orthogonal symmetric idempotents commuting with the
  coefficient matrices, `M n` is the sum of the degrees of the trace determinants of the blocks.
* `flipProj`, `M_eq_flip_blocks`: the two blocks of the spin flip; no hypothesis on the symmetry.
* `reflectWord`, `reflectMatrix`, `symProj`, `M_eq_symmetry_blocks`: the four blocks of the spin
  flip and the reflection of the chain; the commutation of the reflection with the coefficient
  matrices is a hypothesis.

Auxiliary declarations carry the prefix `sym_`. Among them: `sym_proj J σ`, the projection
`(1 ± J)/2` of an involution `J` (`sym_proj_transpose`, `sym_proj_mul_self`,
`sym_proj_mul_of_ne`, `sym_proj_sum`, `sym_proj_commute`, `sym_proj_comm`), and the product of
two commuting complete families of orthogonal symmetric idempotents (`sym_prod_*`). The families
`flipProj n` and `symProj n` are symmetric orthogonal idempotents with sum `1` in the saturated
order (`sym_flipProj_*`, `sym_symProj_*`). The reflection: `reflectWord_reflectWord`,
`reflectMatrix_transpose`, `reflectMatrix_mul_self`, `flipMatrix_mul_reflectMatrix`. -/
noncomputable section
open Finset Polynomial
namespace XXZ.Step37
open Step33 Step34 Step34.Modes Step36

variable {n : ℕ}

/-! ### Membership in the saturated order -/

/-- Under the two finite-chain hypotheses, a symmetric polynomial matrix that commutes with the
coefficient matrices of the transfer matrix lies in the saturated order. -/
theorem mem_order_of_commute (n : ℕ) (h1 : CoeffCommute n) (h2 : FullRank n)
    (E : Matrix (Word n) (Word n) ℚ[X]) (hE : E.transpose = E)
    (hc : ∀ j, E * transferCoeff n j = transferCoeff n j * E) : E ∈ order n := by
  refine const_mem_orderOf
    (Set.range fun j : ℕ => (transferCoeff n j).map (algebraMap ℚ[X] (RatFunc ℚ))) ?_ ?_ ?_ E hE ?_
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    show (transferCoeff n i).map (algebraMap ℚ[X] (RatFunc ℚ)) *
        (transferCoeff n j).map (algebraMap ℚ[X] (RatFunc ℚ)) =
      (transferCoeff n j).map (algebraMap ℚ[X] (RatFunc ℚ)) *
        (transferCoeff n i).map (algebraMap ℚ[X] (RatFunc ℚ))
    rw [← Matrix.map_mul, ← Matrix.map_mul, (h1 i j).eq]
  · rintro _ ⟨j, rfl⟩
    show ((transferCoeff n j).map (algebraMap ℚ[X] (RatFunc ℚ))).transpose =
      (transferCoeff n j).map (algebraMap ℚ[X] (RatFunc ℚ))
    rw [← Matrix.transpose_map, transferCoeff_transpose]
  · have h : Module.finrank (RatFunc ℚ) (jointAlgebra n) = (2*n).choose n := h2
    rw [sector_card]
    exact h
  · rintro _ ⟨j, rfl⟩
    show E.map (algebraMap ℚ[X] (RatFunc ℚ)) *
        (transferCoeff n j).map (algebraMap ℚ[X] (RatFunc ℚ)) =
      (transferCoeff n j).map (algebraMap ℚ[X] (RatFunc ℚ)) *
        E.map (algebraMap ℚ[X] (RatFunc ℚ))
    rw [← Matrix.map_mul, ← Matrix.map_mul, hc j]

/-! ### Blocks of the saturated order -/

/-- For a complete family of orthogonal symmetric idempotents that commute with the coefficient
matrices of the transfer matrix, `M n` is the sum of the degrees of the trace determinants of
the blocks of the saturated order. -/
theorem M_eq_sum_blocks (n : ℕ) (h1 : CoeffCommute n) (h2 : FullRank n)
    {β : Type*} [Fintype β] [DecidableEq β] (e : β → Matrix (Word n) (Word n) ℚ[X])
    (hsym : ∀ b, (e b).transpose = e b) (hidem : ∀ b, e b * e b = e b)
    (horth : ∀ b b', b ≠ b' → e b * e b' = 0) (hsum : ∑ b, e b = 1)
    (hc : ∀ b j, e b * transferCoeff n j = transferCoeff n j * e b)
    {κb : β → Type*} [∀ b, Fintype (κb b)] [∀ b, DecidableEq (κb b)]
    (cb : ∀ b, Module.Basis (κb b) ℚ[X] (blockOrder (order n) (e b))) :
    M n = ∑ b, (traceGram fun i =>
      ((cb b i : blockOrder (order n) (e b)) : Matrix (Word n) (Word n) ℚ[X])).natDegree := by
  rw [M_eq_natDegree n (orderBasis n).2]
  exact traceGram_blocks (jointAlgebra n)
    (fun B hB B' hB' => order_commute n h1 hB hB')
    (fun B hB => order_transpose n h1 hB)
    e (fun b => mem_order_of_commute n h1 h2 (e b) (hsym b) (hc b)) hidem horth hsum
    (orderBasis n).2 cb

/-! ### The two projections of an involution -/

/-- The projection `(1 + J)/2` (for `σ = true`) or `(1 - J)/2` (for `σ = false`) attached to a
matrix `J` of polynomials. -/
def sym_proj {ι : Type*} [DecidableEq ι] (J : Matrix ι ι ℚ[X]) (σ : Bool) : Matrix ι ι ℚ[X] :=
  C (1/2 : ℚ) • (1 + (if σ then (1 : ℚ[X]) else -1) • J)

theorem sym_half_add_half : C (1/2 : ℚ) + C (1/2 : ℚ) = (1 : ℚ[X]) := by
  rw [← C_add, ← C_1]
  norm_num

theorem sym_half_mul_half_mul_two : C (1/2 : ℚ) * C (1/2 : ℚ) * 2 = C (1/2 : ℚ) := by
  linear_combination C (1/2 : ℚ) * sym_half_add_half

theorem sym_sign_mul_self (σ : Bool) :
    (if σ then (1 : ℚ[X]) else -1) * (if σ then (1 : ℚ[X]) else -1) = 1 := by
  cases σ <;> simp

section proj
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem sym_proj_transpose (J : Matrix ι ι ℚ[X]) (hJ : J.transpose = J) (σ : Bool) :
    (sym_proj J σ).transpose = sym_proj J σ := by
  unfold sym_proj
  rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, hJ]

theorem sym_one_add_smul_mul (J : Matrix ι ι ℚ[X]) (hJ : J * J = 1) (a b : ℚ[X]) :
    (1 + a • J) * (1 + b • J) = (1 + a * b) • (1 : Matrix ι ι ℚ[X]) + (a + b) • J := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.one_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_smul, hJ, smul_smul,
    add_smul, add_smul, one_smul]
  abel

/-- The projections are idempotent. -/
theorem sym_proj_mul_self (J : Matrix ι ι ℚ[X]) (hJ : J * J = 1) (σ : Bool) :
    sym_proj J σ * sym_proj J σ = sym_proj J σ := by
  unfold sym_proj
  have h : (1 + (if σ then (1 : ℚ[X]) else -1) * (if σ then (1 : ℚ[X]) else -1)) •
        (1 : Matrix ι ι ℚ[X]) + ((if σ then (1 : ℚ[X]) else -1) + (if σ then (1 : ℚ[X]) else -1)) • J
      = (2 : ℚ[X]) • (1 + (if σ then (1 : ℚ[X]) else -1) • J) := by
    rw [sym_sign_mul_self, smul_add, smul_smul, two_mul, one_add_one_eq_two]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sym_one_add_smul_mul J hJ, h, smul_smul,
    sym_half_mul_half_mul_two]

/-- The two projections are orthogonal. -/
theorem sym_proj_mul_of_ne (J : Matrix ι ι ℚ[X]) (hJ : J * J = 1) {σ τ : Bool} (h : σ ≠ τ) :
    sym_proj J σ * sym_proj J τ = 0 := by
  unfold sym_proj
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sym_one_add_smul_mul J hJ]
  cases σ <;> cases τ
  · exact absurd rfl h
  · simp
  · simp
  · exact absurd rfl h

omit [Fintype ι] in
/-- The two projections add up to the identity. -/
theorem sym_proj_sum (J : Matrix ι ι ℚ[X]) : ∑ σ : Bool, sym_proj J σ = 1 := by
  have e1 : (if (true : Bool) then (1 : ℚ[X]) else -1) = 1 := rfl
  have e2 : (if (false : Bool) then (1 : ℚ[X]) else -1) = -1 := rfl
  have e3 : (1 : Matrix ι ι ℚ[X]) + J + (1 + -J) = (2 : ℚ[X]) • (1 : Matrix ι ι ℚ[X]) := by
    rw [two_smul]
    abel
  have e4 : C (1/2 : ℚ) * 2 = (1 : ℚ[X]) := by
    rw [mul_two, sym_half_add_half]
  rw [Fintype.sum_bool]
  unfold sym_proj
  rw [e1, e2, one_smul, neg_smul, one_smul, ← smul_add, e3, smul_smul, e4, one_smul]

/-- The projections commute with everything that commutes with the involution. -/
theorem sym_proj_commute (J A : Matrix ι ι ℚ[X]) (h : J * A = A * J) (σ : Bool) :
    sym_proj J σ * A = A * sym_proj J σ := by
  unfold sym_proj
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, h]

/-- The projections of two commuting involutions commute. -/
theorem sym_proj_comm (J J' : Matrix ι ι ℚ[X]) (h : J * J' = J' * J) (σ τ : Bool) :
    sym_proj J σ * sym_proj J' τ = sym_proj J' τ * sym_proj J σ :=
  sym_proj_commute J (sym_proj J' τ) (sym_proj_commute J' J h.symm τ).symm σ

end proj

/-! ### Products of two commuting families of idempotents -/

section family
variable {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] {β γ : Type*}

theorem sym_prod_transpose (e : β → Matrix ι ι R) (f : γ → Matrix ι ι R)
    (he : ∀ b, (e b).transpose = e b) (hf : ∀ c, (f c).transpose = f c)
    (hef : ∀ b c, e b * f c = f c * e b) (p : β × γ) :
    (e p.1 * f p.2).transpose = e p.1 * f p.2 := by
  rw [Matrix.transpose_mul, he, hf, hef]

theorem sym_prod_mul (e : β → Matrix ι ι R) (f : γ → Matrix ι ι R)
    (hef : ∀ b c, e b * f c = f c * e b) (b b' : β) (c c' : γ) :
    (e b * f c) * (e b' * f c') = (e b * e b') * (f c * f c') := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (f c), ← hef, Matrix.mul_assoc, Matrix.mul_assoc]

theorem sym_prod_mul_self (e : β → Matrix ι ι R) (f : γ → Matrix ι ι R)
    (he : ∀ b, e b * e b = e b) (hf : ∀ c, f c * f c = f c)
    (hef : ∀ b c, e b * f c = f c * e b) (p : β × γ) :
    (e p.1 * f p.2) * (e p.1 * f p.2) = e p.1 * f p.2 := by
  rw [sym_prod_mul e f hef, he, hf]

theorem sym_prod_mul_of_ne (e : β → Matrix ι ι R) (f : γ → Matrix ι ι R)
    (he : ∀ b b', b ≠ b' → e b * e b' = 0) (hf : ∀ c c', c ≠ c' → f c * f c' = 0)
    (hef : ∀ b c, e b * f c = f c * e b) {p p' : β × γ} (h : p ≠ p') :
    (e p.1 * f p.2) * (e p'.1 * f p'.2) = 0 := by
  rw [sym_prod_mul e f hef]
  by_cases h1 : p.1 = p'.1
  · have h2 : p.2 ≠ p'.2 := fun h2 => h (Prod.ext h1 h2)
    rw [hf _ _ h2, Matrix.mul_zero]
  · rw [he _ _ h1, Matrix.zero_mul]

theorem sym_prod_sum [DecidableEq ι] [Fintype β] [Fintype γ] (e : β → Matrix ι ι R) (f : γ → Matrix ι ι R)
    (he : ∑ b, e b = 1) (hf : ∑ c, f c = 1) : ∑ p : β × γ, e p.1 * f p.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, hf, Matrix.mul_one, he]

theorem sym_prod_commute (e : β → Matrix ι ι R) (f : γ → Matrix ι ι R) (A : Matrix ι ι R)
    (he : ∀ b, e b * A = A * e b) (hf : ∀ c, f c * A = A * f c) (p : β × γ) :
    (e p.1 * f p.2) * A = A * (e p.1 * f p.2) := by
  rw [Matrix.mul_assoc, hf, ← Matrix.mul_assoc, he, Matrix.mul_assoc]

end family

/-! ### The spin flip -/

/-- The projections `(1 ± F)/2` on the even and odd sectors of the spin flip `F`. -/
def flipProj (n : ℕ) (σ : Bool) : Matrix (Word n) (Word n) ℚ[X] :=
  C (1/2 : ℚ) • (1 + (if σ then (1 : ℚ[X]) else -1) • (flipMatrix n).map C)

theorem sym_flipProj_eq (n : ℕ) (σ : Bool) :
    flipProj n σ = sym_proj ((flipMatrix n).map C) σ := rfl

theorem sym_flipProj_transpose (n : ℕ) (σ : Bool) : (flipProj n σ).transpose = flipProj n σ :=
  sym_proj_transpose ((flipMatrix n).map C) (flp_flipMatrix_map_transpose C n) σ

theorem sym_flipProj_mul_self (n : ℕ) (σ : Bool) : flipProj n σ * flipProj n σ = flipProj n σ :=
  sym_proj_mul_self ((flipMatrix n).map C) (flp_flipMatrix_map_mul_self C n) σ

theorem sym_flipProj_mul_of_ne (n : ℕ) {σ τ : Bool} (h : σ ≠ τ) :
    flipProj n σ * flipProj n τ = 0 :=
  sym_proj_mul_of_ne ((flipMatrix n).map C) (flp_flipMatrix_map_mul_self C n) h

theorem sym_flipProj_sum (n : ℕ) : ∑ σ : Bool, flipProj n σ = 1 :=
  sym_proj_sum ((flipMatrix n).map C)

/-- The projections of the spin flip commute with the coefficient matrices. -/
theorem sym_flipProj_commute (n : ℕ) (σ : Bool) (j : ℕ) :
    flipProj n σ * transferCoeff n j = transferCoeff n j * flipProj n σ :=
  sym_proj_commute ((flipMatrix n).map C) (transferCoeff n j) (transferCoeff_flip n j) σ

/-- The projections of the spin flip lie in the saturated order. -/
theorem sym_flipProj_mem_order (n : ℕ) (h1 : CoeffCommute n) (h2 : FullRank n) (σ : Bool) :
    flipProj n σ ∈ order n :=
  mem_order_of_commute n h1 h2 (flipProj n σ) (sym_flipProj_transpose n σ)
    (sym_flipProj_commute n σ)

/-- `M n` is the sum of the degrees of the trace determinants of the even and the odd block of
the spin flip. -/
theorem M_eq_flip_blocks (n : ℕ) (h1 : CoeffCommute n) (h2 : FullRank n)
    {κb : Bool → Type*} [∀ b, Fintype (κb b)] [∀ b, DecidableEq (κb b)]
    (cb : ∀ b, Module.Basis (κb b) ℚ[X] (blockOrder (order n) (flipProj n b))) :
    M n = ∑ b : Bool, (traceGram fun i =>
      ((cb b i : blockOrder (order n) (flipProj n b)) : Matrix (Word n) (Word n) ℚ[X])).natDegree :=
  M_eq_sum_blocks n h1 h2 (flipProj n) (sym_flipProj_transpose n) (sym_flipProj_mul_self n)
    (fun _ _ h => sym_flipProj_mul_of_ne n h) (sym_flipProj_sum n) (sym_flipProj_commute n) cb

/-! ### The reflection of the chain -/

/-- The reflection of a word: its image under the reversal `i ↦ 2n-1-i` of the sites. -/
def reflectWord (s : Word n) : Word n :=
  ⟨s.val.map (Fin.revPerm : Equiv.Perm (Fin (2*n))).toEmbedding, by
    rw [Finset.card_map]
    exact s.property⟩

theorem sym_reflectWord_val (s : Word n) :
    (reflectWord s).val = s.val.map (Fin.revPerm : Equiv.Perm (Fin (2*n))).toEmbedding := rfl

theorem sym_mem_reflectWord (s : Word n) (x : Fin (2*n)) :
    x ∈ (reflectWord s).val ↔ Fin.rev x ∈ s.val := by
  rw [sym_reflectWord_val, Finset.mem_map_equiv, Fin.revPerm_symm, Fin.revPerm_apply]

/-- The reflection is an involution. -/
theorem reflectWord_reflectWord (s : Word n) : reflectWord (reflectWord s) = s := by
  apply Subtype.ext
  ext x
  rw [sym_mem_reflectWord, sym_mem_reflectWord, Fin.rev_rev]

/-- `s' = reflectWord s` is a symmetric relation. -/
theorem sym_eq_reflectWord_comm (s s' : Word n) : s' = reflectWord s ↔ s = reflectWord s' := by
  constructor
  · intro e
    rw [e, reflectWord_reflectWord]
  · intro e
    rw [e, reflectWord_reflectWord]

/-- Complement and reversal commute. -/
theorem sym_flipWord_reflectWord (s : Word n) :
    flipWord (reflectWord s) = reflectWord (flipWord s) := by
  apply Subtype.ext
  ext x
  rw [flp_mem_flipWord, sym_mem_reflectWord, sym_mem_reflectWord, flp_mem_flipWord]

/-- The permutation matrix of the reflection. -/
def reflectMatrix (n : ℕ) : Matrix (Word n) (Word n) ℚ :=
  Matrix.of fun s s' => if s' = reflectWord s then 1 else 0

theorem sym_reflectMatrix_apply (n : ℕ) (s s' : Word n) :
    reflectMatrix n s s' = if s' = reflectWord s then 1 else 0 := rfl

/-- Multiplication on the left by the matrix of the reflection reflects the row index. -/
theorem sym_reflectMatrix_mul_apply (A : Matrix (Word n) (Word n) ℚ) (s' s : Word n) :
    (reflectMatrix n * A) s' s = A (reflectWord s') s := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (reflectWord s')]
  · rw [sym_reflectMatrix_apply, ite_eq_left rfl, one_mul]
  · intro t _ ht
    rw [sym_reflectMatrix_apply, ite_eq_right ht, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Multiplication on the right by the matrix of the reflection reflects the column index. -/
theorem sym_mul_reflectMatrix_apply (A : Matrix (Word n) (Word n) ℚ) (s' s : Word n) :
    (A * reflectMatrix n) s' s = A s' (reflectWord s) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (reflectWord s)]
  · rw [sym_reflectMatrix_apply, ite_eq_left (reflectWord_reflectWord s).symm, mul_one]
  · intro t _ ht
    rw [sym_reflectMatrix_apply,
      ite_eq_right (fun e => ht ((sym_eq_reflectWord_comm t s).mp e)), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The matrix of the reflection is symmetric. -/
theorem reflectMatrix_transpose (n : ℕ) : (reflectMatrix n).transpose = reflectMatrix n := by
  ext s s'
  rw [Matrix.transpose_apply, sym_reflectMatrix_apply, sym_reflectMatrix_apply]
  by_cases h : s' = reflectWord s
  · rw [ite_eq_left h, ite_eq_left ((sym_eq_reflectWord_comm s s').mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun e => h ((sym_eq_reflectWord_comm s s').mpr e))]

/-- The matrix of the reflection is an involution. -/
theorem reflectMatrix_mul_self (n : ℕ) : reflectMatrix n * reflectMatrix n = 1 := by
  ext s s'
  rw [sym_reflectMatrix_mul_apply, sym_reflectMatrix_apply, reflectWord_reflectWord,
    Matrix.one_apply]
  by_cases e : s = s'
  · rw [ite_eq_left e, ite_eq_left e.symm]
  · rw [ite_eq_right e, ite_eq_right (fun e' => e e'.symm)]

/-- The matrices of the flip and of the reflection commute. -/
theorem flipMatrix_mul_reflectMatrix (n : ℕ) :
    flipMatrix n * reflectMatrix n = reflectMatrix n * flipMatrix n := by
  ext s s'
  rw [sym_mul_reflectMatrix_apply, sym_reflectMatrix_mul_apply, flp_flipMatrix_apply,
    flp_flipMatrix_apply]
  by_cases h : s' = flipWord (reflectWord s)
  · have h' : reflectWord s' = flipWord s := by
      rw [h, sym_flipWord_reflectWord, reflectWord_reflectWord]
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬ reflectWord s' = flipWord s := fun e => h (by
      rw [sym_flipWord_reflectWord, ← e, reflectWord_reflectWord])
    rw [ite_eq_right h, ite_eq_right h']

/-- The matrix of the reflection over the polynomials is symmetric. -/
theorem sym_reflectMatrix_map_transpose (n : ℕ) :
    ((reflectMatrix n).map C).transpose = (reflectMatrix n).map C := by
  rw [← Matrix.transpose_map, reflectMatrix_transpose]

/-- The matrix of the reflection over the polynomials is an involution. -/
theorem sym_reflectMatrix_map_mul_self (n : ℕ) :
    (reflectMatrix n).map C * (reflectMatrix n).map C = 1 := by
  rw [← Matrix.map_mul, reflectMatrix_mul_self, Matrix.map_one _ (map_zero C) (map_one C)]

/-- The matrices of the flip and of the reflection over the polynomials commute. -/
theorem sym_flip_reflect_map_comm (n : ℕ) :
    (flipMatrix n).map C * (reflectMatrix n).map C
      = (reflectMatrix n).map C * (flipMatrix n).map C := by
  rw [← Matrix.map_mul, ← Matrix.map_mul, flipMatrix_mul_reflectMatrix]

/-- The four projections on the joint sectors of the spin flip (first sign) and of the
reflection (second sign). -/
def symProj (n : ℕ) (b : Bool × Bool) : Matrix (Word n) (Word n) ℚ[X] :=
  flipProj n b.1 *
    (C (1/2 : ℚ) • (1 + (if b.2 then (1 : ℚ[X]) else -1) • (reflectMatrix n).map C))

theorem sym_symProj_eq (n : ℕ) (b : Bool × Bool) :
    symProj n b
      = sym_proj ((flipMatrix n).map C) b.1 * sym_proj ((reflectMatrix n).map C) b.2 := rfl

/-- The projections of the flip commute with the projections of the reflection. -/
theorem sym_flip_reflect_proj_comm (n : ℕ) (σ τ : Bool) :
    sym_proj ((flipMatrix n).map C) σ * sym_proj ((reflectMatrix n).map C) τ
      = sym_proj ((reflectMatrix n).map C) τ * sym_proj ((flipMatrix n).map C) σ :=
  sym_proj_comm _ _ (sym_flip_reflect_map_comm n) σ τ

theorem sym_symProj_transpose (n : ℕ) (b : Bool × Bool) :
    (symProj n b).transpose = symProj n b :=
  sym_prod_transpose (sym_proj ((flipMatrix n).map C)) (sym_proj ((reflectMatrix n).map C))
    (sym_proj_transpose _ (flp_flipMatrix_map_transpose C n))
    (sym_proj_transpose _ (sym_reflectMatrix_map_transpose n)) (sym_flip_reflect_proj_comm n) b

theorem sym_symProj_mul_self (n : ℕ) (b : Bool × Bool) :
    symProj n b * symProj n b = symProj n b :=
  sym_prod_mul_self (sym_proj ((flipMatrix n).map C)) (sym_proj ((reflectMatrix n).map C))
    (sym_proj_mul_self _ (flp_flipMatrix_map_mul_self C n))
    (sym_proj_mul_self _ (sym_reflectMatrix_map_mul_self n)) (sym_flip_reflect_proj_comm n) b

theorem sym_symProj_mul_of_ne (n : ℕ) {b b' : Bool × Bool} (h : b ≠ b') :
    symProj n b * symProj n b' = 0 :=
  sym_prod_mul_of_ne (sym_proj ((flipMatrix n).map C)) (sym_proj ((reflectMatrix n).map C))
    (fun _ _ hb => sym_proj_mul_of_ne _ (flp_flipMatrix_map_mul_self C n) hb)
    (fun _ _ hc => sym_proj_mul_of_ne _ (sym_reflectMatrix_map_mul_self n) hc)
    (sym_flip_reflect_proj_comm n) h

theorem sym_symProj_sum (n : ℕ) : ∑ b : Bool × Bool, symProj n b = 1 :=
  sym_prod_sum (sym_proj ((flipMatrix n).map C)) (sym_proj ((reflectMatrix n).map C))
    (sym_proj_sum _) (sym_proj_sum _)

/-- If the reflection commutes with the coefficient matrices, so do the four projections. -/
theorem sym_symProj_commute (n : ℕ)
    (hR : ∀ j, (reflectMatrix n).map C * transferCoeff n j
      = transferCoeff n j * (reflectMatrix n).map C) (b : Bool × Bool) (j : ℕ) :
    symProj n b * transferCoeff n j = transferCoeff n j * symProj n b :=
  sym_prod_commute (sym_proj ((flipMatrix n).map C)) (sym_proj ((reflectMatrix n).map C))
    (transferCoeff n j) (fun σ => sym_proj_commute _ _ (transferCoeff_flip n j) σ)
    (fun τ => sym_proj_commute _ _ (hR j) τ) b

/-- If the reflection commutes with the coefficient matrices, the four projections lie in the
saturated order. -/
theorem sym_symProj_mem_order (n : ℕ) (h1 : CoeffCommute n) (h2 : FullRank n)
    (hR : ∀ j, (reflectMatrix n).map C * transferCoeff n j
      = transferCoeff n j * (reflectMatrix n).map C) (b : Bool × Bool) :
    symProj n b ∈ order n :=
  mem_order_of_commute n h1 h2 (symProj n b) (sym_symProj_transpose n b)
    (sym_symProj_commute n hR b)

/-- If the reflection commutes with the coefficient matrices of the transfer matrix, `M n` is
the sum of the degrees of the trace determinants of the four blocks of the spin flip and the
reflection. -/
theorem M_eq_symmetry_blocks (n : ℕ) (h1 : CoeffCommute n) (h2 : FullRank n)
    (hR : ∀ j, (reflectMatrix n).map C * transferCoeff n j
      = transferCoeff n j * (reflectMatrix n).map C)
    {κb : Bool × Bool → Type*} [∀ b, Fintype (κb b)] [∀ b, DecidableEq (κb b)]
    (cb : ∀ b, Module.Basis (κb b) ℚ[X] (blockOrder (order n) (symProj n b))) :
    M n = ∑ b : Bool × Bool, (traceGram fun i =>
      ((cb b i : blockOrder (order n) (symProj n b)) : Matrix (Word n) (Word n) ℚ[X])).natDegree :=
  M_eq_sum_blocks n h1 h2 (symProj n) (sym_symProj_transpose n) (sym_symProj_mul_self n)
    (fun _ _ h => sym_symProj_mul_of_ne n h) (sym_symProj_sum n) (sym_symProj_commute n hR) cb

end XXZ.Step37
