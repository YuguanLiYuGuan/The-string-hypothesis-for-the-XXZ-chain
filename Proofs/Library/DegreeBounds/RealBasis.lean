import Mathlib
import XXZ.Step37Defs
import XXZ.Step37Order
import XXZ.Step37Gram
import XXZ.Step37Walls
import XXZ.Step37Transfer
import XXZ.Step37TransferPoly

/-! Step 37. A basis of the saturated order indexed by the words, and its real form.

From the two finite-chain hypotheses `CoeffCommute n` and `FullRank n` we obtain a basis of
`order n` indexed by `Word n`. Its members are symmetric and commute; read over `ℝ[x]` they
commute with `realH n = 2K + x W`; the degree of their trace determinant is `M n`, and the
trace determinant of their values at `x = 0` does not vanish.

* `realMap`, `realK`, `realH`: the real forms.
* `transferCoeff_mem_order`, `order_commute`, `order_transpose`: the saturated order contains
  the coefficient matrices, is commutative and consists of symmetric matrices.
* `traceGram_map`, `realK_hop`.
* `exists_real_family`: the real family.
* `order_commute_transfer`: the value at `x = 0` of a member of the order commutes with the
  transfer matrix at the free point. -/
noncomputable section
open Finset Real Polynomial
namespace XXZ.Step37
open Step33 Step34 Step34.Modes Step36

/-! ### Real forms -/

/-- Polynomials over `ℚ` read as polynomials over `ℝ`. -/
def realMap : ℚ[X] →+* ℝ[X] := Polynomial.mapRingHom (algebraMap ℚ ℝ)

/-- Twice the hopping matrix, with real entries. -/
def realK (n : ℕ) : Matrix (Word n) (Word n) ℝ := (hopQ n).map fun q : ℚ => 2 * (q : ℝ)

/-- `2K + x W` over `ℝ[x]`: twice the hopping matrix plus `x` times the number of domain
walls. -/
def realH (n : ℕ) : Matrix (Word n) (Word n) ℝ[X] :=
  (realK n).map C + Matrix.diagonal fun s : Word n => C ((domainWallCount s : ℕ) : ℝ) * X

theorem rb_realMap_apply (q : ℚ[X]) : realMap q = q.map (algebraMap ℚ ℝ) := rfl

theorem rb_realMap_C (q : ℚ) : realMap (C q) = C (q : ℝ) := by
  rw [rb_realMap_apply, map_C]
  rfl

theorem rb_realMap_X : realMap X = X := by
  rw [rb_realMap_apply, map_X]

theorem rb_realK_apply (n : ℕ) (s s' : Word n) : realK n s s' = 2 * ((hopQ n s s' : ℚ) : ℝ) :=
  rfl

/-! ### The saturated order -/

/-- The coefficient matrices of the transfer matrix lie in the saturated order. -/
theorem transferCoeff_mem_order (n j : ℕ) : transferCoeff n j ∈ order n :=
  sat_mem_orderOf_adjoin (Set.mem_range_self j)

/-- If the coefficient matrices commute, the saturated order is commutative. -/
theorem order_commute (n : ℕ) (h1 : CoeffCommute n) {B B' : Matrix (Word n) (Word n) ℚ[X]}
    (hB : B ∈ order n) (hB' : B' ∈ order n) : B * B' = B' * B := by
  refine orderOf_adjoin_commute
    (Set.range fun j : ℕ => (transferCoeff n j).map (algebraMap ℚ[X] (RatFunc ℚ))) ?_ hB hB'
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  show (transferCoeff n i).map (algebraMap ℚ[X] (RatFunc ℚ)) *
      (transferCoeff n j).map (algebraMap ℚ[X] (RatFunc ℚ)) =
    (transferCoeff n j).map (algebraMap ℚ[X] (RatFunc ℚ)) *
      (transferCoeff n i).map (algebraMap ℚ[X] (RatFunc ℚ))
  rw [← Matrix.map_mul, ← Matrix.map_mul, (h1 i j).eq]

/-- If the coefficient matrices commute, the saturated order consists of symmetric matrices. -/
theorem order_transpose (n : ℕ) (h1 : CoeffCommute n) {B : Matrix (Word n) (Word n) ℚ[X]}
    (hB : B ∈ order n) : B.transpose = B :=
  grm_order_transpose n h1 B hB

/-- The trace determinant commutes with ring homomorphisms. -/
theorem traceGram_map {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {S S' : Type*} [CommRing S] [CommRing S'] (f : S →+* S') (B : κ → Matrix ι ι S) :
    traceGram (fun i => (B i).map f) = f (traceGram B) :=
  grm_traceGram_map f B

/-- Nonzero entries of `realK` raise the position sum by at most one. -/
theorem realK_hop (n : ℕ) {s s' : Word n} (h : realK n s s' ≠ 0) : posSum s' ≤ posSum s + 1 := by
  apply hopQ_ne_zero
  intro h0
  apply h
  rw [rb_realK_apply, h0, Rat.cast_zero, mul_zero]

/-! ### The matrix `realH` and the first coefficient -/

/-- `realH` in terms of the coefficient of `t` of the transfer matrix:
`2K + x W = -(A₁ + x)/2`. -/
theorem rb_realH_eq (n : ℕ) (hn : 1 ≤ n) :
    realH n = C (-1/2 : ℝ) • ((transferCoeff n 1).map realMap
      + (X : ℝ[X]) • (1 : Matrix (Word n) (Word n) ℝ[X])) := by
  have hc : (2 : ℝ[X]) * C (-1/2 : ℝ) = -1 := by
    rw [← map_ofNat (C : ℝ →+* ℝ[X]) 2, ← C_mul]
    norm_num
  refine Matrix.ext fun s s' => ?_
  by_cases hs : s = s'
  · subst hs
    simp only [realH, transferCoeff_one n hn, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply_eq,
      Matrix.diagonal_apply_eq, smul_eq_mul, map_sub, map_neg, map_mul, map_ofNat, mul_one,
      rb_realMap_C, rb_realMap_X, rb_realK_apply, Rat.cast_natCast]
    linear_combination
      (2 * C ((hopQ n s s : ℚ) : ℝ) + C ((domainWallCount s : ℕ) : ℝ) * X) * hc
  · simp only [realH, transferCoeff_one n hn, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply_ne hs,
      Matrix.diagonal_apply_ne _ hs, smul_eq_mul, map_sub, map_neg, map_mul, map_ofNat,
      map_zero, mul_zero, rb_realMap_C, rb_realK_apply]
    linear_combination (2 * C ((hopQ n s s' : ℚ) : ℝ)) * hc

/-- The real form of a member of the saturated order commutes with `realH`. -/
theorem rb_commute_realH (n : ℕ) (hn : 1 ≤ n) (h1 : CoeffCommute n)
    {B : Matrix (Word n) (Word n) ℚ[X]} (hB : B ∈ order n) :
    B.map realMap * realH n = realH n * B.map realMap := by
  have h := order_commute n h1 hB (transferCoeff_mem_order n 1)
  have h' : B.map realMap * (transferCoeff n 1).map realMap
      = (transferCoeff n 1).map realMap * B.map realMap := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, h]
  rw [rb_realH_eq n hn, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, h',
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

/-! ### The basis indexed by the words -/

/-- Under `FullRank n` the chosen basis of the saturated order has as many members as there
are words. -/
theorem rb_card (n : ℕ) (h2 : FullRank n) :
    Fintype.card (Fin (orderBasis n).1) = Fintype.card (Word n) := by
  have h2' : Module.finrank (RatFunc ℚ) (jointAlgebra n) = (2*n).choose n := h2
  rw [card_basis_orderOf (jointAlgebra n) (orderBasis n).2, h2', sector_card]

/-- The chosen basis of the saturated order, indexed by the words. -/
def rb_basis (n : ℕ) (h2 : FullRank n) : Module.Basis (Word n) ℚ[X] (order n) :=
  (orderBasis n).2.reindex (Fintype.equivOfCardEq (rb_card n h2))

/-- **The real family.** Under the two finite-chain hypotheses there is a basis of the
saturated order indexed by the words whose real forms are symmetric, commute with each other
and with `realH n`; the degree of their trace determinant is `M n`, and the trace determinant
of their values at `x = 0` does not vanish. -/
theorem exists_real_family (n : ℕ) (hn : 1 ≤ n) (h1 : CoeffCommute n) (h2 : FullRank n) :
    ∃ Bq : Word n → Matrix (Word n) (Word n) ℚ[X],
      (∀ i, Bq i ∈ order n) ∧
      (∀ i, ((Bq i).map realMap).transpose = (Bq i).map realMap) ∧
      (∀ i j, (Bq i).map realMap * (Bq j).map realMap
        = (Bq j).map realMap * (Bq i).map realMap) ∧
      (∀ j, (Bq j).map realMap * realH n = realH n * (Bq j).map realMap) ∧
      (traceGram fun i => (Bq i).map realMap).natDegree = M n ∧
      traceGram (fun i => ((Bq i).map realMap).map (Polynomial.eval (0 : ℝ))) ≠ 0 := by
  have hmem : ∀ i, ((rb_basis n h2 i : order n) : Matrix (Word n) (Word n) ℚ[X]) ∈ order n :=
    fun i => (rb_basis n h2 i).2
  refine ⟨fun i => ((rb_basis n h2 i : order n) : Matrix (Word n) (Word n) ℚ[X]), hmem,
    fun i => ?_, fun i j => ?_, fun j => rb_commute_realH n hn h1 (hmem j), ?_, ?_⟩
  · rw [← Matrix.transpose_map, order_transpose n h1 (hmem i)]
  · rw [← Matrix.map_mul, ← Matrix.map_mul, order_commute n h1 (hmem i) (hmem j)]
  · have e := grm_traceGram_natDegree_mapPoly (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
      (fun i => ((rb_basis n h2 i : order n) : Matrix (Word n) (Word n) ℚ[X]))
    exact e.trans (M_eq_natDegree n (rb_basis n h2)).symm
  · have e1 := grm_traceGram_eval (0 : ℝ)
      (fun i => ((rb_basis n h2 i : order n) : Matrix (Word n) (Word n) ℚ[X]).map realMap)
    have e2 : (traceGram fun i =>
          ((rb_basis n h2 i : order n) : Matrix (Word n) (Word n) ℚ[X]).map realMap)
        = (traceGram fun i =>
          ((rb_basis n h2 i : order n) : Matrix (Word n) (Word n) ℚ[X])).map (algebraMap ℚ ℝ) :=
      grm_traceGram_mapPoly (algebraMap ℚ ℝ)
        (fun i => ((rb_basis n h2 i : order n) : Matrix (Word n) (Word n) ℚ[X]))
    rw [e2, eval_zero_map] at e1
    intro h0
    rw [← e1] at h0
    exact grm_order_traceGram_eval_ne n h1 (rb_basis n h2) 0
      ((map_eq_zero (algebraMap ℚ ℝ)).mp h0)

/-! ### Commutation with the transfer matrix at the free point -/

/-- The value at `x = 0` of the real form of a polynomial is the value of `tr_ev 0 t` on the
constant polynomial in `t`. -/
theorem rb_ev_C (t : ℝ) (q : ℚ[X]) : tr_ev (0 : ℝ) t (C q) = (realMap q).eval 0 := by
  rw [tr_ev_apply, eval₂_C, coe_eval₂RingHom, rb_realMap_apply, eval_map]

/-- **The value at `x = 0` of a member of the saturated order commutes with the transfer
matrix at the free point** (weights `1`, `t`, `c` with `c² = 1 + t²`). -/
theorem order_commute_transfer (n : ℕ) (h1 : CoeffCommute n) {B : Matrix (Word n) (Word n) ℚ[X]}
    (hB : B ∈ order n) (t c : ℝ) (hc : c * c = 1 + t * t) :
    (transfer (L := 2*n) (M := n) 1 t c : Matrix (Word n) (Word n) ℝ)
        * (B.map realMap).map (Polynomial.eval (0 : ℝ))
      = (B.map realMap).map (Polynomial.eval (0 : ℝ))
        * (transfer (L := 2*n) (M := n) 1 t c : Matrix (Word n) (Word n) ℝ) := by
  have hcomm := transferPoly_commute n B
    (fun j => order_commute n h1 hB (transferCoeff_mem_order n j))
  have hT : (transferPoly n).map (tr_ev (0 : ℝ) t) = transfer (L := 2*n) (M := n) 1 t c :=
    tr_transferPoly_ev (0 : ℝ) t c (by linear_combination hc) n
  have hBm : (B.map C).map (tr_ev (0 : ℝ) t) = (B.map realMap).map (Polynomial.eval (0 : ℝ)) := by
    refine Matrix.ext fun s s' => ?_
    rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply]
    exact rb_ev_C t (B s s')
  have h : (B.map C * transferPoly n).map (tr_ev (0 : ℝ) t)
      = (transferPoly n * B.map C).map (tr_ev (0 : ℝ) t) := by rw [hcomm]
  rw [Matrix.map_mul, Matrix.map_mul, hT, hBm] at h
  exact h.symm

end XXZ.Step37
