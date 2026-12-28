import Mathlib
import XXZ.Step37Defs

/-! Step 37, module Gram. The trace determinant `traceGram` of a basis of the saturated order
`orderOf A`.

* Change of the family: `grm_traceMatrix_congr`, `grm_traceGram_transition`,
  `grm_traceGram_reindex`; for a family of elements of the order and a basis of the order,
  `grm_traceGram_family`, `grm_traceGram_dvd_family`; for two bases `grm_traceGram_basis` (the
  trace determinants differ by the square of a nonzero constant) and
  `traceGram_natDegree_basis` (the degree does not depend on the basis).
* Saturation: `grm_saturated`; a rational combination of a basis that vanishes at a rational
  point is trivial, `grm_eq_zero_of_eval_eq_zero`.
* Ring homomorphisms: `grm_traceGram_map`, `grm_traceGram_mapPoly`,
  `grm_traceGram_natDegree_mapPoly`, `grm_traceGram_eval`.
* Orders of symmetric matrices: `grm_orderOf_transpose`, `grm_adjoin_transpose`; the trace
  determinant has no rational zero, `grm_traceGram_eval_ne`, in particular
  `traceGram_eval_zero_ne`.
* The saturated order of the transfer matrix: the coefficient matrices are symmetric
  (`grm_transferCoeff_transpose`), so if they commute the order consists of symmetric matrices
  (`grm_order_transpose`) and `grm_order_traceGram_eval_ne`, `grm_tracePoly_eval_zero_ne`,
  `grm_tracePoly_ne_zero` hold.
* The normalizations used by the paper: `M_eq_natDegree`, `natDegree_comp_two_mul`,
  `exists_primitive_integral`. -/
noncomputable section
open Finset Real Polynomial
namespace XXZ.Step37
open Step33 Step34 Step34.Modes Step36

section gram
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Change of the family -/

omit [DecidableEq ι] in
/-- The trace matrices of two families related by a transition matrix `P`:
`B' j = ∑ i, P i j • B i`. -/
theorem grm_traceMatrix_congr {S : Type*} [CommRing S] {κ κ' : Type*} [Fintype κ]
    (B : κ → Matrix ι ι S) (B' : κ' → Matrix ι ι S) (P : Matrix κ κ' S)
    (hP : ∀ j, B' j = ∑ i, P i j • B i) :
    (Matrix.of fun j j' => (B' j * B' j').trace) =
      P.transpose * (Matrix.of fun i i' => (B i * B i').trace) * P := by
  ext j j'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  rw [hP j, hP j']
  simp only [Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun i _ => ?_
  ring

omit [DecidableEq ι] in
/-- A square transition matrix multiplies the trace determinant by the square of its
determinant. -/
theorem grm_traceGram_transition {S : Type*} [CommRing S] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B B' : κ → Matrix ι ι S) (P : Matrix κ κ S) (hP : ∀ j, B' j = ∑ i, P i j • B i) :
    traceGram B' = P.det ^ 2 * traceGram B := by
  unfold traceGram
  rw [grm_traceMatrix_congr B B' P hP, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

omit [DecidableEq ι] in
/-- The trace determinant does not depend on the names of the indices. -/
theorem grm_traceGram_reindex {S : Type*} [CommRing S] {κ κ' : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype κ'] [DecidableEq κ'] (B' : κ' → Matrix ι ι S) (e : κ ≃ κ') :
    (traceGram fun i => B' (e i)) = traceGram B' := by
  unfold traceGram
  exact Matrix.det_submatrix_equiv_self e (Matrix.of fun i j => (B' i * B' j).trace)

omit [DecidableEq ι] in
/-- The trace determinant commutes with ring homomorphisms. -/
theorem grm_traceGram_map {S T : Type*} [CommRing S] [CommRing T] {κ : Type*} [Fintype κ]
    [DecidableEq κ] (f : S →+* T) (B : κ → Matrix ι ι S) :
    (traceGram fun i => (B i).map f) = f (traceGram B) := by
  unfold traceGram
  rw [RingHom.map_det]
  congr 1
  ext i j
  rw [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    AddMonoidHom.map_trace, Matrix.map_mul]

omit [DecidableEq ι] in
/-- The trace determinant of polynomial matrices commutes with a change of the coefficient
ring. -/
theorem grm_traceGram_mapPoly {R T : Type*} [CommRing R] [CommRing T] {κ : Type*} [Fintype κ]
    [DecidableEq κ] (f : R →+* T) (B : κ → Matrix ι ι R[X]) :
    (traceGram fun i => (B i).map (Polynomial.map f)) = (traceGram B).map f :=
  grm_traceGram_map (Polynomial.mapRingHom f) B

omit [DecidableEq ι] in
/-- An injective change of the coefficient ring does not change the degree of the trace
determinant. -/
theorem grm_traceGram_natDegree_mapPoly {R T : Type*} [CommRing R] [CommRing T] {κ : Type*}
    [Fintype κ] [DecidableEq κ] (f : R →+* T) (hf : Function.Injective f)
    (B : κ → Matrix ι ι R[X]) :
    (traceGram fun i => (B i).map (Polynomial.map f)).natDegree = (traceGram B).natDegree := by
  rw [grm_traceGram_mapPoly, natDegree_map_eq_of_injective hf]

omit [DecidableEq ι] in
/-- The value of the trace determinant of polynomial matrices at a point. -/
theorem grm_traceGram_eval {R : Type*} [CommRing R] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (a : R) (B : κ → Matrix ι ι R[X]) :
    (traceGram B).eval a = traceGram fun i => (B i).map (Polynomial.eval a) :=
  (grm_traceGram_map (Polynomial.evalRingHom a) B).symm

variable (A : Subalgebra (RatFunc ℚ) (Matrix ι ι (RatFunc ℚ)))

/-- Membership in the order, unfolded. -/
theorem grm_mem_orderOf {B : Matrix ι ι ℚ[X]} :
    B ∈ orderOf A ↔ B.map (algebraMap ℚ[X] (RatFunc ℚ)) ∈ A := Iff.rfl

/-- A family of elements of the order, indexed like a basis `b` of the order: its trace
determinant is the trace determinant of the basis times the square of the determinant of the
coordinates of the family. -/
theorem grm_traceGram_family {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℚ[X] (orderOf A)) (B' : κ → orderOf A) :
    (traceGram fun i => ((B' i : orderOf A) : Matrix ι ι ℚ[X]))
      = (b.toMatrix B').det ^ 2 * (traceGram fun i => ((b i : orderOf A) : Matrix ι ι ℚ[X])) := by
  refine grm_traceGram_transition _ _ (b.toMatrix B') fun j => ?_
  have h := b.sum_toMatrix_smul_self B' j
  conv_lhs => rw [← h]
  simp only [Submodule.coe_sum, Submodule.coe_smul]

/-- The trace determinant of a basis of the order divides the trace determinant of every family
of elements of the order with the same index type. -/
theorem grm_traceGram_dvd_family {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℚ[X] (orderOf A)) (B' : κ → orderOf A) :
    (traceGram fun i => ((b i : orderOf A) : Matrix ι ι ℚ[X])) ∣
      (traceGram fun i => ((B' i : orderOf A) : Matrix ι ι ℚ[X])) :=
  Dvd.intro_left _ (grm_traceGram_family A b B').symm

/-- Two bases of the order: the trace determinants differ by the square of a nonzero
constant. -/
theorem grm_traceGram_basis {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ']
    [DecidableEq κ'] (b : Module.Basis κ ℚ[X] (orderOf A))
    (b' : Module.Basis κ' ℚ[X] (orderOf A)) :
    ∃ u : ℚ, u ≠ 0 ∧
      (traceGram fun i => ((b' i : orderOf A) : Matrix ι ι ℚ[X]))
        = C (u ^ 2) * (traceGram fun i => ((b i : orderOf A) : Matrix ι ι ℚ[X])) := by
  classical
  let e : κ ≃ κ' := b.indexEquiv b'
  let b'' : Module.Basis κ ℚ[X] (orderOf A) := b'.reindex e.symm
  have hb'' : ∀ i, b'' i = b' (e i) := fun i => by simp [b'']
  have hPP : b.toMatrix b'' * b''.toMatrix b = 1 := b.toMatrix_mul_toMatrix_flip b''
  have hunit : IsUnit (b.toMatrix b'').det := Matrix.isUnit_det_of_right_inverse hPP
  have h1 := grm_traceGram_family A b b''
  have h2 : (traceGram fun i => ((b'' i : orderOf A) : Matrix ι ι ℚ[X]))
      = traceGram fun i => ((b' i : orderOf A) : Matrix ι ι ℚ[X]) := by
    have h3 := grm_traceGram_reindex (fun i => ((b' i : orderOf A) : Matrix ι ι ℚ[X])) e
    rw [← h3]
    congr 1
    funext i
    rw [hb'' i]
  obtain ⟨u, hu, huP⟩ := Polynomial.isUnit_iff.mp hunit
  refine ⟨u, hu.ne_zero, ?_⟩
  rw [← h2, h1, ← huP, C_pow]

/-- The degree of the trace determinant of a basis of the order does not depend on the
basis. -/
theorem traceGram_natDegree_basis {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ']
    [DecidableEq κ'] (b : Module.Basis κ ℚ[X] (orderOf A))
    (b' : Module.Basis κ' ℚ[X] (orderOf A)) :
    (traceGram fun i => ((b i : orderOf A) : Matrix ι ι ℚ[X])).natDegree
      = (traceGram fun i => ((b' i : orderOf A) : Matrix ι ι ℚ[X])).natDegree := by
  obtain ⟨u, hu, h⟩ := grm_traceGram_basis A b b'
  rw [h, natDegree_C_mul (pow_ne_zero 2 hu)]

/-! ### Saturation -/

/-- The order is saturated: a polynomial matrix with a nonzero polynomial multiple in the order
lies in the order. -/
theorem grm_saturated (q : ℚ[X]) (hq : q ≠ 0) (N : Matrix ι ι ℚ[X]) (h : q • N ∈ orderOf A) :
    N ∈ orderOf A := by
  rw [grm_mem_orderOf] at h ⊢
  have h2 : (q • N).map (algebraMap ℚ[X] (RatFunc ℚ)) =
      (algebraMap ℚ[X] (RatFunc ℚ) q) • N.map (algebraMap ℚ[X] (RatFunc ℚ)) := by
    ext i j
    simp
  have h3 : algebraMap ℚ[X] (RatFunc ℚ) q ≠ 0 := by
    intro h0
    apply hq
    apply RatFunc.algebraMap_injective ℚ
    rw [h0, map_zero]
  have h4 := A.smul_mem h (algebraMap ℚ[X] (RatFunc ℚ) q)⁻¹
  rw [h2, smul_smul, inv_mul_cancel₀ h3, one_smul] at h4
  exact h4

/-- The values at a rational point `a` of a basis of the order are linearly independent over
`ℚ`: a rational combination of the basis all of whose entries vanish at `a` is trivial. -/
theorem grm_eq_zero_of_eval_eq_zero {κ : Type*} [Fintype κ]
    (b : Module.Basis κ ℚ[X] (orderOf A)) (a : ℚ) (c : κ → ℚ)
    (h : ∀ i j, ((∑ k, C (c k) • ((b k : orderOf A) : Matrix ι ι ℚ[X])) i j).eval a = 0) :
    c = 0 := by
  let w : orderOf A := ∑ k, C (c k) • b k
  have hw : (w : Matrix ι ι ℚ[X]) = ∑ k, C (c k) • ((b k : orderOf A) : Matrix ι ι ℚ[X]) := by
    simp only [w, Submodule.coe_sum, Submodule.coe_smul]
  -- `w = (X - a) • N`
  let N : Matrix ι ι ℚ[X] := Matrix.of fun i j => (w : Matrix ι ι ℚ[X]) i j /ₘ (X - C a)
  have hwN : (w : Matrix ι ι ℚ[X]) = (X - C a) • N := by
    refine Matrix.ext fun i j => ?_
    have h1 : ((w : Matrix ι ι ℚ[X]) i j).IsRoot a := by
      rw [hw]
      exact h i j
    exact (mul_divByMonic_eq_iff_isRoot.mpr h1).symm
  have hN : N ∈ orderOf A := by
    apply grm_saturated A (X - C a) (X_sub_C_ne_zero a)
    rw [← hwN]
    exact w.2
  have hw' : w = (X - C a) • (⟨N, hN⟩ : orderOf A) := Subtype.ext hwN
  funext i
  have h1 := congrArg (fun x => b.repr x i) hw'
  simp only [w, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
  rw [b.repr_sum_self] at h1
  have h2 := congrArg (Polynomial.eval a) h1
  simpa using h2

/-! ### Orders of symmetric matrices -/

/-- If the subalgebra consists of symmetric matrices, so does its order. -/
theorem grm_orderOf_transpose (hA : ∀ B ∈ A, B.transpose = B) :
    ∀ B ∈ orderOf A, B.transpose = B := by
  intro B hB
  have h := hA _ hB
  refine Matrix.ext fun i j => ?_
  have h1 := congrFun (congrFun h i) j
  exact RatFunc.algebraMap_injective ℚ h1

/-- For an order of symmetric matrices, the trace determinant of a basis has no rational
zero. -/
theorem grm_traceGram_eval_ne {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℚ[X] (orderOf A)) (hsym : ∀ B ∈ orderOf A, B.transpose = B) (a : ℚ) :
    (traceGram fun i => ((b i : orderOf A) : Matrix ι ι ℚ[X])).eval a ≠ 0 := by
  intro h0
  set G : Matrix κ κ ℚ[X] := Matrix.of fun i j =>
    (((b i : orderOf A) : Matrix ι ι ℚ[X]) * ((b j : orderOf A) : Matrix ι ι ℚ[X])).trace with hG
  -- the value of the trace matrix at `a` is singular
  have hdet : (G.map (Polynomial.eval a)).det = 0 := by
    have h := RingHom.map_det (Polynomial.evalRingHom a) G
    rw [RingHom.mapMatrix_apply, Polynomial.coe_evalRingHom] at h
    rw [← h]
    exact h0
  obtain ⟨c, hc, hGc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hGc' : ∀ i, ∑ j, (G i j).eval a * c j = 0 := by
    intro i
    have h := congrFun hGc i
    simpa [Matrix.mulVec, dotProduct] using h
  -- the combination of the basis with the coefficients `c`
  let w : orderOf A := ∑ i, C (c i) • b i
  let v : Matrix ι ι ℚ[X] := (w : Matrix ι ι ℚ[X])
  have hv : v = ∑ i, C (c i) • ((b i : orderOf A) : Matrix ι ι ℚ[X]) := by
    simp only [v, w, Submodule.coe_sum, Submodule.coe_smul]
  have hvsym : ∀ i j, v j i = v i j := by
    intro i j
    have h := congrFun (congrFun (hsym v w.2) i) j
    simpa [Matrix.transpose_apply] using h
  -- `trace (v * v)` vanishes at `a`, and it is the sum of the squares of the entries
  have htr : ((v * v).trace).eval a = ∑ i, c i * ∑ j, (G i j).eval a * c j := by
    rw [hv]
    simp only [Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, eval_finsetSum, eval_mul, eval_C, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hG, Matrix.of_apply]
    rw [Matrix.trace_mul_comm ((b j : orderOf A) : Matrix ι ι ℚ[X])]
    ring
  have hev : ((v * v).trace).eval a = 0 := by
    rw [htr]
    exact Finset.sum_eq_zero fun i _ => by rw [hGc' i, mul_zero]
  have hsq : ((v * v).trace).eval a = ∑ i, ∑ j, ((v i j).eval a) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, eval_finsetSum, eval_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hvsym i j, sq]
  have hzero : ∀ i j, (v i j).eval a = 0 := by
    rw [hsq] at hev
    intro i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg ((v i j).eval a))).mp hev i
      (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg ((v i j).eval a))).mp h1 j (Finset.mem_univ j)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h2
  apply hc
  refine grm_eq_zero_of_eval_eq_zero A b a c fun i j => ?_
  rw [← hv]
  exact hzero i j

/-- For an order of symmetric matrices, the trace determinant of a basis does not vanish at
`x = 0`. -/
theorem traceGram_eval_zero_ne {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℚ[X] (orderOf A)) (hsym : ∀ B ∈ orderOf A, B.transpose = B) :
    (traceGram fun i => ((b i : orderOf A) : Matrix ι ι ℚ[X])).eval 0 ≠ 0 :=
  grm_traceGram_eval_ne A b hsym 0

/-- The algebra generated by pairwise commuting symmetric matrices consists of symmetric
matrices. -/
theorem grm_adjoin_transpose {K : Type*} [CommRing K] (s : Set (Matrix ι ι K))
    (hs : ∀ B ∈ s, B.transpose = B) (hc : ∀ B ∈ s, ∀ B' ∈ s, Commute B B') :
    ∀ B ∈ Algebra.adjoin K s, B.transpose = B := by
  have hcomm : ∀ x ∈ Algebra.adjoin K s, ∀ y ∈ Algebra.adjoin K s, Commute x y := by
    intro x hx y hy
    refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy fun B hB => ?_
    exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hx
      fun B' hB' => hc B hB B' hB').symm
  intro B hB
  induction hB using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap r => rw [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_transpose]
  | add x y hx hy ihx ihy => rw [Matrix.transpose_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    rw [Matrix.transpose_mul, ihx, ihy]
    exact (hcomm x hx y hy).eq.symm

end gram

/-! ### The saturated order of the transfer matrix -/

/-- The double row is a symmetric matrix. -/
theorem grm_doubleRow_transpose {R : Type*} [CommRing R] {L : ℕ} (a b c : R) :
    (doubleRow (L := L) a b c).transpose = doubleRow a b c := by
  unfold doubleRow
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The transfer matrix in gate form is a symmetric matrix. -/
theorem grm_transfer_transpose {R : Type*} [CommRing R] {L M : ℕ} (a b c : R) :
    (transfer (L := L) (M := M) a b c).transpose = transfer a b c := by
  have h1 : ∀ S S' : Conf L, doubleRow a b c S S' = doubleRow a b c S' S := fun S S' =>
    congrFun (congrFun (grm_doubleRow_transpose a b c) S') S
  refine Matrix.ext fun s s' => ?_
  show doubleRow a b c (lift s') (lift s) + doubleRow a b c (insert 0 (lift s')) (insert 0 (lift s))
    = doubleRow a b c (lift s) (lift s') + doubleRow a b c (insert 0 (lift s)) (insert 0 (lift s'))
  rw [h1 (lift s') (lift s), h1 (insert 0 (lift s')) (insert 0 (lift s))]

/-- The coefficient matrices of the transfer matrix of the paper are symmetric. -/
theorem grm_transferCoeff_transpose (n j : ℕ) :
    (transferCoeff n j).transpose = transferCoeff n j := by
  unfold transferCoeff transferPoly transferUniv
  rw [← Matrix.transpose_map, ← Matrix.transpose_map, grm_transfer_transpose]

/-- If the coefficient matrices of the transfer matrix commute, the saturated order consists of
symmetric matrices. -/
theorem grm_order_transpose (n : ℕ) (hcomm : CoeffCommute n) :
    ∀ B ∈ order n, B.transpose = B := by
  refine grm_orderOf_transpose (jointAlgebra n) (grm_adjoin_transpose _ ?_ ?_)
  · rintro _ ⟨j, rfl⟩
    show ((transferCoeff n j).map (algebraMap ℚ[X] (RatFunc ℚ))).transpose = _
    rw [← Matrix.transpose_map, grm_transferCoeff_transpose n j]
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    show (transferCoeff n i).map (algebraMap ℚ[X] (RatFunc ℚ)) *
        (transferCoeff n j).map (algebraMap ℚ[X] (RatFunc ℚ)) =
      (transferCoeff n j).map (algebraMap ℚ[X] (RatFunc ℚ)) *
        (transferCoeff n i).map (algebraMap ℚ[X] (RatFunc ℚ))
    rw [← Matrix.map_mul, ← Matrix.map_mul, (hcomm i j).eq]

/-- If the coefficient matrices of the transfer matrix commute, the trace determinant of a basis
of the saturated order has no rational zero. -/
theorem grm_order_traceGram_eval_ne (n : ℕ) (hcomm : CoeffCommute n) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (b : Module.Basis κ ℚ[X] (order n)) (a : ℚ) :
    (traceGram fun i => ((b i : order n) : Matrix (Word n) (Word n) ℚ[X])).eval a ≠ 0 :=
  grm_traceGram_eval_ne (jointAlgebra n) b (grm_order_transpose n hcomm) a

/-- If the coefficient matrices of the transfer matrix commute, the trace determinant of the
saturated order does not vanish at `x = 0`. -/
theorem grm_tracePoly_eval_zero_ne (n : ℕ) (hcomm : CoeffCommute n) :
    (tracePoly n).eval 0 ≠ 0 :=
  traceGram_eval_zero_ne (jointAlgebra n) (orderBasis n).2 (grm_order_transpose n hcomm)

/-- If the coefficient matrices of the transfer matrix commute, the trace determinant of the
saturated order is not the zero polynomial. -/
theorem grm_tracePoly_ne_zero (n : ℕ) (hcomm : CoeffCommute n) : tracePoly n ≠ 0 := by
  intro h
  apply grm_tracePoly_eval_zero_ne n hcomm
  rw [h, eval_zero]

/-! ### Normalizations -/

/-- `M n` is the degree of the trace determinant of any basis of the saturated order. -/
theorem M_eq_natDegree (n : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℚ[X] (order n)) :
    M n = (traceGram fun i => ((b i : order n) : Matrix (Word n) (Word n) ℚ[X])).natDegree :=
  traceGram_natDegree_basis (jointAlgebra n) (orderBasis n).2 b

/-- The substitution `x = 2Δ` does not change the degree. -/
theorem natDegree_comp_two_mul (q : ℚ[X]) : (q.comp (C 2 * X)).natDegree = q.natDegree := by
  rw [natDegree_comp, natDegree_C_mul_X (2:ℚ) two_ne_zero, mul_one]

/-- Every nonzero rational polynomial has a nonzero rational multiple that comes from a primitive
integer polynomial with positive leading coefficient; the degree is the same. -/
theorem exists_primitive_integral (q : ℚ[X]) (hq : q ≠ 0) :
    ∃ (r : Polynomial ℤ) (c : ℚ), c ≠ 0 ∧ r.IsPrimitive ∧ 0 < r.leadingCoeff ∧
      r.map (Int.castRingHom ℚ) = C c * q ∧ r.natDegree = q.natDegree := by
  -- clear the denominators and take the primitive part
  have key : ∃ (r : Polynomial ℤ) (c : ℚ), c ≠ 0 ∧ r.IsPrimitive ∧
      r.map (Int.castRingHom ℚ) = C c * q := by
    obtain ⟨d, hd, hdq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) q
    set p : Polynomial ℤ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) q with hpdef
    have hd0 : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hd)
    have h2 : p.map (Int.castRingHom ℚ) = C (d : ℚ) * q := by
      rw [← algebraMap_int_eq, hdq]
      ext k
      simp
    have hp0 : p ≠ 0 := by
      intro h
      rw [h, Polynomial.map_zero] at h2
      exact (mul_ne_zero (C_ne_zero.mpr hd0) hq) h2.symm
    have hc0 : (p.content : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (content_eq_zero_iff.not.mpr hp0)
    refine ⟨p.primPart, (d : ℚ) / (p.content : ℚ), div_ne_zero hd0 hc0, p.isPrimitive_primPart, ?_⟩
    have h1 : p.map (Int.castRingHom ℚ) =
        C (p.content : ℚ) * p.primPart.map (Int.castRingHom ℚ) := by
      conv_lhs => rw [p.eq_C_content_mul_primPart]
      rw [Polynomial.map_mul, Polynomial.map_C]
      rfl
    have h3 : C (p.content : ℚ) * p.primPart.map (Int.castRingHom ℚ) = C (d : ℚ) * q := by
      rw [← h1, h2]
    have h4 : (C ((d : ℚ) / (p.content : ℚ)) : ℚ[X]) * q
        = C ((p.content : ℚ))⁻¹ * (C (d : ℚ) * q) := by
      rw [← mul_assoc, ← C_mul, inv_mul_eq_div]
    rw [h4, ← h3, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul]
  obtain ⟨r, c, hc, hr, hmap⟩ := key
  have hinj : Function.Injective (Int.castRingHom ℚ) := (Int.castRingHom ℚ).injective_int
  have hdeg : r.natDegree = q.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj r, hmap, natDegree_C_mul hc]
  have hlc : r.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hr.ne_zero
  -- change the sign if the leading coefficient is negative
  rcases lt_or_gt_of_ne hlc with hneg | hpos
  · refine ⟨-r, -c, neg_ne_zero.mpr hc, ?_, ?_, ?_, ?_⟩
    · intro a ha
      exact hr a ((dvd_neg).mp ha)
    · rw [leadingCoeff_neg]
      exact neg_pos.mpr hneg
    · rw [Polynomial.map_neg, hmap, C_neg, neg_mul]
    · rw [natDegree_neg, hdeg]
  · exact ⟨r, c, hc, hr, hpos, hmap, hdeg⟩

end XXZ.Step37
