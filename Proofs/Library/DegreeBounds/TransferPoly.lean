import Mathlib
import XXZ.Step37Defs
import XXZ.Step37Transfer
import XXZ.Step37FirstOrder
import XXZ.Step37Walls

/-! Step 37. Properties of the polynomial transfer matrix `transferPoly` of `Step37Defs` and of
its coefficient matrices `transferCoeff`.

* `transferUniv_even`, `transferPoly_map`, `transferPoly_transpose`, `transferCoeff_transpose`:
  restatements of results of `Step37Transfer`.
* `transferCoeff_zero`, `transferCoeff_one`: the first two coefficient matrices, read off from
  the first-order expansion of `Step37FirstOrder` over the dual numbers `ℚ[x][ε]`.
* `transferPoly_commute`: a matrix over `ℚ[x]` that commutes with all coefficient matrices
  commutes with the polynomial transfer matrix. -/
noncomputable section
open Finset Real Polynomial
namespace XXZ.Step37
open Step33 Step34 Step34.Modes Step36

/-! ### Restatements -/

/-- The entries of `transferUniv` are even polynomials in the weight `c`. -/
theorem transferUniv_even (n : ℕ) (s' s : Word n) :
    Polynomial.expand ℚ[X][X] 2 (Polynomial.contract 2 (transferUniv n s' s))
      = transferUniv n s' s :=
  tr_expand_contract_transferUniv n s' s

/-- Specialization of the transfer matrix of the paper. -/
theorem transferPoly_map {S : Type*} [CommRing S] (n : ℕ) (φ : ℚ[X][X] →+* S) (c₀ : S)
    (hc : c₀ * c₀ = φ kappa) :
    (transferPoly n).map φ
      = (transfer (L := 2*n) (M := n) 1 (φ X) c₀ : Matrix (Word n) (Word n) S) :=
  tr_transferPoly_map φ c₀ ((sq c₀).trans hc) n

theorem transferPoly_transpose (n : ℕ) : (transferPoly n).transpose = transferPoly n :=
  tr_transferPoly_transpose n

theorem transferCoeff_transpose (n j : ℕ) :
    (transferCoeff n j).transpose = transferCoeff n j :=
  tr_transferCoeff_transpose n j

/-! ### Dual numbers -/

/-- The inclusion of `ℚ[x]` in the dual numbers `ℚ[x][ε]`. -/
def tp_inl : ℚ[X] →+* DualNumber ℚ[X] := algebraMap ℚ[X] (DualNumber ℚ[X])

theorem tp_fst_inl (a : ℚ[X]) : (tp_inl a).fst = a := rfl

theorem tp_snd_inl (a : ℚ[X]) : (tp_inl a).snd = 0 := rfl

/-- `t ↦ ε`: the homomorphism `ℚ[x][t] → ℚ[x][ε]`; it keeps the terms of degree at most one
in `t`. -/
def tp_phi : ℚ[X][X] →+* DualNumber ℚ[X] := eval₂RingHom tp_inl DualNumber.eps

theorem tp_phi_C (a : ℚ[X]) : tp_phi (C a) = tp_inl a := by
  unfold tp_phi
  rw [coe_eval₂RingHom, eval₂_C]

theorem tp_phi_X : tp_phi X = DualNumber.eps := by
  unfold tp_phi
  rw [coe_eval₂RingHom, eval₂_X]

/-- The two components of `tp_phi q` are the first two coefficients of `q`. -/
theorem tp_phi_fst_snd (q : ℚ[X][X]) :
    (tp_phi q).fst = q.coeff 0 ∧ (tp_phi q).snd = q.coeff 1 := by
  induction q using Polynomial.induction_on with
  | C a =>
    rw [tp_phi_C, tp_fst_inl, tp_snd_inl, coeff_C_zero, coeff_C_succ]
    exact ⟨rfl, rfl⟩
  | add p q hp hq =>
    rw [map_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, coeff_add, coeff_add,
      hp.1, hp.2, hq.1, hq.2]
    exact ⟨rfl, rfl⟩
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, tp_phi_X, TrivSqZeroExt.fst_mul, DualNumber.snd_mul,
      DualNumber.fst_eps, DualNumber.snd_eps, mul_zero, mul_zero, add_zero, mul_one, ih.1,
      coeff_mul_X_zero, coeff_mul_X]
    exact ⟨rfl, rfl⟩

theorem tp_fst_phi (q : ℚ[X][X]) : (tp_phi q).fst = q.coeff 0 := (tp_phi_fst_snd q).1

theorem tp_snd_phi (q : ℚ[X][X]) : (tp_phi q).snd = q.coeff 1 := (tp_phi_fst_snd q).2

theorem tp_fst_add_eps (a b : ℚ[X]) : (tp_inl a + DualNumber.eps * tp_inl b).fst = a := by
  rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, DualNumber.fst_eps, zero_mul, add_zero,
    tp_fst_inl]

theorem tp_snd_add_eps (a b : ℚ[X]) : (tp_inl a + DualNumber.eps * tp_inl b).snd = b := by
  rw [TrivSqZeroExt.snd_add, DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps,
    zero_mul, one_mul, zero_add, tp_snd_inl, zero_add, tp_fst_inl]

/-- `g = -x/2`: the first-order coefficient of the weight `c = 1 + g t + …`. -/
def tp_g : ℚ[X] := C (-1/2 : ℚ) * X

theorem tp_two_mul_g : 2 * tp_g = -X := by
  unfold tp_g
  have h2 : (2 : ℚ[X]) = C 2 := (map_ofNat C 2).symm
  rw [h2, ← mul_assoc, ← C_mul]
  norm_num

/-- The weight `c₀ = 1 + ε g` squares to the image of `κ`. -/
theorem tp_c_mul_c :
    (1 + DualNumber.eps * tp_inl tp_g) * (1 + DualNumber.eps * tp_inl tp_g) = tp_phi kappa := by
  have h1 : (1 + DualNumber.eps * tp_inl tp_g) * (1 + DualNumber.eps * tp_inl tp_g)
      = 1 + DualNumber.eps * (2 * tp_inl tp_g)
        + (DualNumber.eps * DualNumber.eps) * (tp_inl tp_g * tp_inl tp_g) := by ring
  have h2 : (2 : DualNumber ℚ[X]) * tp_inl tp_g = -tp_inl X := by
    rw [← map_ofNat tp_inl 2, ← map_mul, tp_two_mul_g, map_neg]
  rw [h1, h2, DualNumber.eps_mul_eps, zero_mul, add_zero, tr_map_kappa, tp_phi_C, tp_phi_X,
    DualNumber.eps_pow_two, add_zero]
  ring

/-- The image of an entry of `transferPoly` in the dual numbers. -/
theorem tp_phi_transferPoly (n : ℕ) (hn : 1 ≤ n) (s' s : Word n) :
    tp_phi (transferPoly n s' s) =
      tp_inl (if s' = s then 2 else 0) + DualNumber.eps * tp_inl
        ((if s' = s then -X - 2 * X * (domainWallCount s : ℚ[X]) else 0)
          + 4 * ((univ.filter fun j : Fin (2*n-1) => hop s j = some s').card : ℚ[X])) := by
  have h := transferPoly_map n tp_phi _ tp_c_mul_c
  rw [tp_phi_X] at h
  have h1 := congrFun (congrFun h s') s
  rw [Matrix.map_apply] at h1
  rw [h1, transfer_first_order DualNumber.eps (tp_inl tp_g) DualNumber.eps_mul_eps hn s' s]
  have h2 : (2 : DualNumber ℚ[X]) * tp_inl tp_g = -tp_inl X := by
    rw [← map_ofNat tp_inl 2, ← map_mul, tp_two_mul_g, map_neg]
  have h4 : (4 : DualNumber ℚ[X]) * tp_inl tp_g = -(2 * tp_inl X) := by
    have e : (4 : DualNumber ℚ[X]) * tp_inl tp_g = 2 * (2 * tp_inl tp_g) := by ring
    rw [e, h2]
    ring
  by_cases hs : s' = s
  · rw [ite_eq_left hs, ite_eq_left hs, ite_eq_left hs, h2, h4]
    simp only [map_add, map_sub, map_mul, map_neg, map_ofNat, map_natCast]
    ring
  · rw [ite_eq_right hs, ite_eq_right hs, ite_eq_right hs]
    simp only [map_mul, map_zero, map_ofNat, map_natCast, zero_add]

/-! ### The first two coefficient matrices -/

theorem tp_transferCoeff_apply (n j : ℕ) (s' s : Word n) :
    transferCoeff n j s' s = (transferPoly n s' s).coeff j := rfl

/-- **The constant term of the transfer matrix is twice the identity.** -/
theorem transferCoeff_zero (n : ℕ) (hn : 1 ≤ n) :
    transferCoeff n 0 = (2 : ℚ[X]) • (1 : Matrix (Word n) (Word n) ℚ[X]) := by
  refine Matrix.ext fun s' s => ?_
  rw [tp_transferCoeff_apply, ← tp_fst_phi, tp_phi_transferPoly n hn, tp_fst_add_eps,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hs : s' = s
  · rw [ite_eq_left hs, ite_eq_left hs, mul_one]
  · rw [ite_eq_right hs, ite_eq_right hs, mul_zero]

/-- **The coefficient of `t` of the transfer matrix**: `-x - 4 K - 2 x W`, with the hopping
matrix `K` and the diagonal matrix `W` of the numbers of domain walls. -/
theorem transferCoeff_one (n : ℕ) (hn : 1 ≤ n) :
    transferCoeff n 1 = -((X : ℚ[X]) • (1 : Matrix (Word n) (Word n) ℚ[X]))
        - (4 : ℚ[X]) • (hopQ n).map C
        - (2 * X : ℚ[X]) • Matrix.diagonal (fun s : Word n => (C (domainWallCount s : ℚ) : ℚ[X])) := by
  refine Matrix.ext fun s' s => ?_
  rw [tp_transferCoeff_apply, ← tp_snd_phi, tp_phi_transferPoly n hn, tp_snd_add_eps,
    Matrix.sub_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, hopQ_symm s' s, wal_hopQ_apply, map_neg, map_natCast]
  by_cases hs : s' = s
  · rw [ite_eq_left hs, ite_eq_left hs, ite_eq_left hs, hs, map_natCast]
    ring
  · rw [ite_eq_right hs, ite_eq_right hs, ite_eq_right hs]
    ring

/-! ### Commutation with the polynomial transfer matrix -/

/-- **A matrix over `ℚ[x]` that commutes with all coefficient matrices commutes with the
polynomial transfer matrix.** -/
theorem transferPoly_commute (n : ℕ) (B : Matrix (Word n) (Word n) ℚ[X])
    (h : ∀ j, B * transferCoeff n j = transferCoeff n j * B) :
    B.map C * transferPoly n = transferPoly n * B.map C := by
  refine Matrix.ext fun s' s => ?_
  refine AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_)
  have h1 := congrFun (congrFun (h j) s') s
  rw [Matrix.mul_apply, Matrix.mul_apply] at h1
  rw [Matrix.mul_apply, Matrix.mul_apply, finsetSum_coeff, finsetSum_coeff]
  simp only [Matrix.map_apply, coeff_C_mul, coeff_mul_C]
  exact h1

end XXZ.Step37
