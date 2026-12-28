import Mathlib
import XXZ.Step37Defs
import XXZ.Step37Transfer

/-! Step 37. Spin-flip symmetry of the double-row transfer matrix at half filling.

Complementing the occupied set of a configuration of the auxiliary site and the chain leaves
every gate invariant (`flp_gate_compl`), hence the row (`flp_row_compl`) and the double row
(`flp_doubleRow_compl`). At half filling the complement of a word is again a word (`flipWord`).
On lifted words the complement exchanges the two states of the auxiliary site
(`flp_lift_flipWord`, `flp_insert_lift_flipWord`), so the two terms of the partial trace are
exchanged and the transfer matrix is invariant (`transfer_flip`). The permutation matrix
`flipMatrix` of the flip is a symmetric involution and commutes with the coefficient matrices
of the transfer matrix of the paper (`transferCoeff_flip`). -/
noncomputable section
open Finset Polynomial
namespace XXZ.Step37
open Step33 Step34 Step34.Modes Step36

variable {n : ℕ}

/-! ### Matrices invariant under a simultaneous reindexing of rows and columns -/

/-- The identity matrix is invariant under the simultaneous reindexing of rows and columns by an
injective map. -/
theorem flp_one_invariant {ι : Type*} [DecidableEq ι] {R : Type*} [CommRing R] {σ : ι → ι}
    (hσ : Function.Injective σ) (i j : ι) :
    (1 : Matrix ι ι R) (σ i) (σ j) = (1 : Matrix ι ι R) i j := by
  rw [Matrix.one_apply, Matrix.one_apply]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left (congrArg σ h)]
  · rw [ite_eq_right h, ite_eq_right (fun e => h (hσ e))]

/-- The product of two matrices that are invariant under the simultaneous reindexing of rows
and columns by a bijection is invariant. -/
theorem flp_mul_invariant {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] {σ : ι → ι}
    (hσ : Function.Bijective σ) {A B : Matrix ι ι R} (hA : ∀ i j, A (σ i) (σ j) = A i j)
    (hB : ∀ i j, B (σ i) (σ j) = B i j) (i j : ι) : (A * B) (σ i) (σ j) = (A * B) i j := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← hσ.sum_comp fun k => A (σ i) k * B k (σ j)]
  exact Finset.sum_congr rfl fun k _ => by rw [hA, hB]

/-- The product of a list of invariant matrices is invariant. -/
theorem flp_list_prod_invariant {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    {σ : ι → ι} (hσ : Function.Bijective σ) (l : List (Matrix ι ι R))
    (h : ∀ A ∈ l, ∀ i j, A (σ i) (σ j) = A i j) :
    ∀ i j, l.prod (σ i) (σ j) = l.prod i j := by
  induction l with
  | nil =>
    intro i j
    rw [List.prod_nil]
    exact flp_one_invariant hσ.injective i j
  | cons A l ih =>
    intro i j
    rw [List.prod_cons]
    exact flp_mul_invariant hσ (h A (List.mem_cons.mpr (Or.inl rfl)))
      (ih fun B hB => h B (List.mem_cons.mpr (Or.inr hB))) i j

/-! ### The complement of a configuration -/

section gates
variable {R : Type*} [CommRing R] {L : ℕ}

/-- Exchanging two neighbouring sites commutes with the complement. -/
theorem flp_bondFlip_compl (j : Fin L) (S : Conf L) : bondFlip j Sᶜ = (bondFlip j S)ᶜ := by
  ext r
  rw [mem_bondFlip, Finset.mem_compl, Finset.mem_compl, mem_bondFlip]

/-- A gate is invariant under the complement of both configurations. -/
theorem flp_gate_compl (a b c : R) (j : Fin L) (S' S : Conf L) :
    gate a b c j S'ᶜ Sᶜ = gate a b c j S' S := by
  have h : (j.castSucc ∈ Sᶜ ↔ j.succ ∈ Sᶜ) ↔ (j.castSucc ∈ S ↔ j.succ ∈ S) := by
    rw [Finset.mem_compl, Finset.mem_compl, not_iff_not]
  rw [tr_gate_apply, tr_gate_apply, flp_bondFlip_compl]
  by_cases h1 : S' = S
  · rw [ite_eq_left h1, ite_eq_left (congrArg compl h1)]
    by_cases h2 : (j.castSucc ∈ S ↔ j.succ ∈ S)
    · rw [ite_eq_left h2, ite_eq_left (h.mpr h2)]
    · rw [ite_eq_right h2, ite_eq_right (fun e => h2 (h.mp e))]
  · rw [ite_eq_right h1, ite_eq_right (fun e => h1 (compl_injective e))]
    by_cases h3 : S' = bondFlip j S
    · rw [ite_eq_left h3, ite_eq_left (congrArg compl h3)]
    · rw [ite_eq_right h3, ite_eq_right (fun e => h3 (compl_injective e))]

/-- The row is invariant under the complement of both configurations. -/
theorem flp_row_compl (a b c : R) (S' S : Conf L) :
    row (L := L) a b c S'ᶜ Sᶜ = row a b c S' S := by
  unfold row
  refine flp_list_prod_invariant
    (compl_bijective : Function.Bijective (compl : Conf L → Conf L)) _ ?_ S' S
  intro A hA T' T
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hA
  exact flp_gate_compl a b c j T' T

/-- The double row is invariant under the complement of both configurations. -/
theorem flp_doubleRow_compl (a b c : R) (S' S : Conf L) :
    doubleRow (L := L) a b c S'ᶜ Sᶜ = doubleRow a b c S' S := by
  have hT : ∀ T' T : Conf L,
      (row (L := L) a b c).transpose T'ᶜ Tᶜ = (row (L := L) a b c).transpose T' T := by
    intro T' T
    rw [Matrix.transpose_apply, Matrix.transpose_apply]
    exact flp_row_compl a b c T T'
  unfold doubleRow
  exact flp_mul_invariant (compl_bijective : Function.Bijective (compl : Conf L → Conf L))
    (fun T' T => flp_row_compl a b c T' T) hT S' S

end gates

/-! ### The flip of a word -/

/-- The complementary word: occupied and empty sites are exchanged. At half filling it has
again `n` occupied sites. -/
def flipWord (s : Word n) : Word n :=
  ⟨s.valᶜ, by rw [Finset.card_compl, Fintype.card_fin, s.property]; omega⟩

theorem flp_flipWord_val (s : Word n) : (flipWord s).val = s.valᶜ := rfl

theorem flp_mem_flipWord (s : Word n) (x : Fin (2*n)) : x ∈ (flipWord s).val ↔ x ∉ s.val := by
  rw [flp_flipWord_val, Finset.mem_compl]

theorem flipWord_flipWord (s : Word n) : flipWord (flipWord s) = s := by
  apply Subtype.ext
  rw [flp_flipWord_val, flp_flipWord_val, compl_compl]

theorem flp_flipWord_injective : Function.Injective (flipWord : Word n → Word n) :=
  Function.LeftInverse.injective flipWord_flipWord

/-- `s' = flipWord s` is a symmetric relation. -/
theorem flp_eq_flipWord_comm (s s' : Word n) : s' = flipWord s ↔ s = flipWord s' := by
  constructor
  · intro e
    rw [e, flipWord_flipWord]
  · intro e
    rw [e, flipWord_flipWord]

/-- The lift of the flipped word is the complement of the lifted word with the auxiliary site
occupied. -/
theorem flp_lift_flipWord (s : Word n) :
    lift (flipWord s) = (insert (0 : Fin (2*n+1)) (lift s))ᶜ := by
  ext r
  refine Fin.cases ?_ (fun x => ?_) r
  · refine iff_of_false (tr_zero_notMem_lift _) ?_
    rw [Finset.mem_compl, not_not]
    exact Finset.mem_insert_self _ _
  · rw [tr_succ_mem_lift, flp_mem_flipWord, Finset.mem_compl, Finset.mem_insert, tr_succ_mem_lift]
    exact ⟨fun h h' => h (h'.resolve_left (Fin.succ_ne_zero x)), fun h h' => h (Or.inr h')⟩

/-- The lift of the flipped word with the auxiliary site occupied is the complement of the
lifted word. -/
theorem flp_insert_lift_flipWord (s : Word n) :
    insert (0 : Fin (2*n+1)) (lift (flipWord s)) = (lift s)ᶜ := by
  ext r
  refine Fin.cases ?_ (fun x => ?_) r
  · exact iff_of_true (Finset.mem_insert_self _ _) (Finset.mem_compl.mpr (tr_zero_notMem_lift s))
  · rw [Finset.mem_insert, tr_succ_mem_lift, flp_mem_flipWord, Finset.mem_compl, tr_succ_mem_lift]
    exact ⟨fun h => h.resolve_left (Fin.succ_ne_zero x), Or.inr⟩

/-- **Spin-flip symmetry of the transfer matrix at half filling**: the complement exchanges the
two terms of the partial trace over the auxiliary site. -/
theorem transfer_flip {R : Type*} [CommRing R] (a b c : R) (s' s : Word n) :
    (transfer (L := 2*n) (M := n) a b c : Matrix (Word n) (Word n) R) (flipWord s') (flipWord s)
      = transfer a b c s' s := by
  rw [tr_transfer_apply, tr_transfer_apply, flp_insert_lift_flipWord, flp_insert_lift_flipWord,
    flp_lift_flipWord, flp_lift_flipWord, flp_doubleRow_compl, flp_doubleRow_compl]
  exact add_comm _ _

/-! ### The matrix of the flip -/

/-- The permutation matrix of the flip. -/
def flipMatrix (n : ℕ) : Matrix (Word n) (Word n) ℚ :=
  Matrix.of fun s s' => if s' = flipWord s then 1 else 0

theorem flp_flipMatrix_apply (n : ℕ) (s s' : Word n) :
    flipMatrix n s s' = if s' = flipWord s then 1 else 0 := rfl

theorem flipMatrix_transpose (n : ℕ) : (flipMatrix n).transpose = flipMatrix n := by
  ext s s'
  rw [Matrix.transpose_apply, flp_flipMatrix_apply, flp_flipMatrix_apply]
  by_cases h : s' = flipWord s
  · rw [ite_eq_left h, ite_eq_left ((flp_eq_flipWord_comm s s').mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun e => h ((flp_eq_flipWord_comm s s').mpr e))]

/-- Multiplication on the left by the matrix of the flip (with entries mapped to any semiring)
flips the row index. -/
theorem flp_map_mul_apply {R : Type*} [Semiring R] (f : ℚ →+* R)
    (A : Matrix (Word n) (Word n) R) (s' s : Word n) :
    ((flipMatrix n).map f * A) s' s = A (flipWord s') s := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (flipWord s')]
  · rw [Matrix.map_apply, flp_flipMatrix_apply, ite_eq_left rfl, map_one, one_mul]
  · intro t _ ht
    rw [Matrix.map_apply, flp_flipMatrix_apply, ite_eq_right ht, map_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Multiplication on the right by the matrix of the flip (with entries mapped to any semiring)
flips the column index. -/
theorem flp_mul_map_apply {R : Type*} [Semiring R] (f : ℚ →+* R)
    (A : Matrix (Word n) (Word n) R) (s' s : Word n) :
    (A * (flipMatrix n).map f) s' s = A s' (flipWord s) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (flipWord s)]
  · rw [Matrix.map_apply, flp_flipMatrix_apply, ite_eq_left (flipWord_flipWord s).symm, map_one,
      mul_one]
  · intro t _ ht
    rw [Matrix.map_apply, flp_flipMatrix_apply,
      ite_eq_right (fun e => ht ((flp_eq_flipWord_comm t s).mp e)), map_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem flipMatrix_mul_self (n : ℕ) : flipMatrix n * flipMatrix n = 1 := by
  ext s s'
  rw [Matrix.mul_apply, Finset.sum_eq_single (flipWord s)]
  · rw [flp_flipMatrix_apply, flp_flipMatrix_apply, ite_eq_left rfl, one_mul, flipWord_flipWord,
      Matrix.one_apply]
    by_cases e : s = s'
    · rw [ite_eq_left e, ite_eq_left e.symm]
    · rw [ite_eq_right e, ite_eq_right (fun e' => e e'.symm)]
  · intro t _ ht
    rw [flp_flipMatrix_apply, ite_eq_right ht, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The image of the matrix of the flip under a ring homomorphism is symmetric. -/
theorem flp_flipMatrix_map_transpose {R : Type*} [Semiring R] (f : ℚ →+* R) (n : ℕ) :
    ((flipMatrix n).map f).transpose = (flipMatrix n).map f := by
  rw [← Matrix.transpose_map, flipMatrix_transpose]

/-- The image of the matrix of the flip under a ring homomorphism is an involution. -/
theorem flp_flipMatrix_map_mul_self {R : Type*} [Semiring R] (f : ℚ →+* R) (n : ℕ) :
    (flipMatrix n).map f * (flipMatrix n).map f = 1 := by
  rw [← Matrix.map_mul, flipMatrix_mul_self, Matrix.map_one _ (map_zero f) (map_one f)]

/-! ### The transfer matrix of the paper -/

theorem flp_transferUniv_flipWord (n : ℕ) (s' s : Word n) :
    transferUniv n (flipWord s') (flipWord s) = transferUniv n s' s :=
  transfer_flip (R := ℚ[X][X][X]) 1 (C X) X s' s

theorem flp_transferPoly_flipWord (n : ℕ) (s' s : Word n) :
    transferPoly n (flipWord s') (flipWord s) = transferPoly n s' s := by
  unfold transferPoly
  rw [Matrix.map_apply, Matrix.map_apply, flp_transferUniv_flipWord]

theorem flp_transferCoeff_flipWord (n j : ℕ) (s' s : Word n) :
    transferCoeff n j (flipWord s') (flipWord s) = transferCoeff n j s' s := by
  unfold transferCoeff
  rw [Matrix.map_apply, Matrix.map_apply, flp_transferPoly_flipWord]

/-- **The flip commutes with the coefficient matrices of the transfer matrix.** -/
theorem transferCoeff_flip (n j : ℕ) :
    (flipMatrix n).map C * transferCoeff n j = transferCoeff n j * (flipMatrix n).map C := by
  ext s' s
  rw [flp_map_mul_apply, flp_mul_map_apply, ← flp_transferCoeff_flipWord n j s' (flipWord s),
    flipWord_flipWord]

end XXZ.Step37
