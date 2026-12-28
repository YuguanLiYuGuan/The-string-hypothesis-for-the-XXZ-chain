import XXZ.PhaseThreeFrozenColumns
import XXZ.PhaseThreeGrid

/-! Real anchor, unit and endpoint multiplicities. See manuscript/anchor_signs.md.
One factor of X+1 removed from a reciprocal polynomial of even degree
leaves a reciprocal polynomial of odd degree. -/

noncomputable section
open Polynomial
namespace XXZ.Step61.Fixed.Anchor
open FusionPhysicalFrozenColumnRoots

theorem occ_inv {O : Multiset ℂ} (nz : ∀ z ∈ O, z ≠ 0) {y : ℂ} (ny : y ≠ 0) :
    (occ O).eval y = (occ O).eval 0 * y^O.card * (occ (inverses O)).eval y⁻¹ := by
  induction O using Multiset.induction_on with
  | empty => simp [occ,inverses]
  | cons x O ih =>
    have nx := nz x (by simp)
    have h := ih (fun z hz => nz z (by simp [hz]))
    simp only [occ,inverses,Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,eval_mul,
      eval_sub,eval_X,eval_C,pow_succ, zero_sub] at *
    rw [h]
    field_simp
    ring

theorem occ_constant {O : Multiset ℂ} (nz : ∀ z ∈ O, z ≠ 0)
    (inv : O = inverses O) (np : (occ O).eval 1 ≠ 0) :
    (occ O).eval 0 = 1 := by
  have h := occ_inv nz one_ne_zero
  rw [← inv,one_pow,mul_one,inv_one] at h
  exact mul_right_cancel₀ np (h.symm.trans (one_mul _).symm)

theorem occ_reciprocal {O : Multiset ℂ} (nz : ∀ z ∈ O, z ≠ 0)
    (inv : O = inverses O) (np : (occ O).eval 1 ≠ 0) {y : ℂ} (ny : y ≠ 0) :
    (occ O).eval y = y^O.card * (occ O).eval y⁻¹ := by
  have h := occ_inv nz ny
  rwa [← inv,occ_constant nz inv np,one_mul] at h

theorem occ_double {O : Multiset ℂ} (nz : ∀ z ∈ O, z ≠ 0)
    (inv : O = inverses O) (np : (occ O).eval 1 ≠ 0) (even : Even O.card)
    (hm : -1 ∈ O) : (occ O).derivative.eval (-1) = 0 := by
  classical
  let P := O.erase (-1)
  have eq : O = -1 ::ₘ P := (Multiset.cons_erase hm).symm
  have ip : P = inverses P := by
    have r := inv
    conv_lhs at r => rw [eq]
    conv_rhs at r => rw [eq]
    simpa only [inverses, Multiset.map_cons,inv_neg, inv_one,Multiset.cons_inj_right] using r
  have split : occ O = (X+1)*occ P := by
    conv_lhs => rw [eq]
    simp [occ]
  rw [split,derivative_mul,eval_add,eval_mul,eval_mul, derivative_add,derivative_X,
    derivative_one, add_zero,eval_one,eval_add,eval_X,eval_one,neg_add_cancel,zero_mul,add_zero,
    one_mul]
  have po : (occ P).eval 1 ≠ 0 := fun h => np (by rw [split,eval_mul,h,mul_zero])
  have np' : ∀ z ∈ P, z ≠ 0 := fun z hz => nz z (by rw [eq];simp [hz])
  have od : Odd P.card := by
    rw [eq,Multiset.card_cons] at even
    simpa [Nat.even_add_one, Nat.not_even_iff_odd] using even
  have h := occ_reciprocal np' ip po (neg_ne_zero.mpr one_ne_zero)
  rw [od.neg_one_pow,inv_neg,inv_one] at h
  linear_combination h / 2

theorem make_row {O : Multiset ℂ} {d : ℕ} {ε : Bool} {B : ℂ[X]}
    (hd : 0 < d) (fac : G d ε = occ O * B) (np : (occ O).eval 1 ≠ 0)
    (ev : Even d → Even O.card) (nz : ∀ z ∈ O, z ≠ 0) (inv : O = inverses O) :
    Row d ε O B := by
  have evzero (z : ℂ) (hz : z ∈ O) : (occ O).eval z = 0 :=
    (Polynomial.mem_roots (occ_monic O).ne_zero).mp ((occ_roots _).symm ▸ hz)
  refine ⟨hd, fac, fun h => np (evzero _ h), ?_⟩
  intro y hy hf
  have z := evzero _ hy
  have eq := congrArg (fun Q : ℂ[X] => Q.derivative.eval y) fac
  let U : ℂ[X] := if ε then 1+X else 1
  let C₀ : ℂ[X] := 1-X^d
  have d' : C₀.derivative.eval y ≠ 0 := by
    simp [C₀, derivative_X_pow,hd.ne',pow_ne_zero _ (nz y hy)]
  change (C₀ * U).derivative.eval y = (occ O * B).derivative.eval y at eq
  rw [derivative_mul,derivative_mul,eval_add,eval_add,eval_mul,eval_mul,eval_mul,eval_mul,hf,
    z,mul_zero,zero_mul,add_zero] at eq
  have g : C₀.eval y * U.eval y = 0 := by
    rw [← eval_mul,show C₀ * U = G d ε from rfl,fac,eval_mul,z,zero_mul]
  have u : U.eval y = 0 := by
    by_contra un
    rw [(mul_eq_zero.mp g).resolve_right un,zero_mul,add_zero] at eq
    exact mul_ne_zero d' un eq
  have et : ε = true := by by_contra hh; simp [U,hh] at u
  have ey : y = -1 := by
    simp [U,et] at u
    exact eq_neg_of_add_eq_zero_right u
  have du : U.derivative = 1 := by simp [U,et]
  have y0 : C₀.eval y = 0 := by simpa only [u,du,eval_one,mul_zero,zero_add,mul_one] using eq
  have ed : Even d := by
    by_contra hd'
    simp [C₀,ey,(Nat.not_even_iff_odd.mp hd').neg_one_pow] at y0
  have hd0 : (occ O).derivative.eval y = 0 := by rw [ey];exact occ_double nz inv np (ev ed) (ey ▸ hy)
  have r : (C₀ * U).derivative.derivative.eval y = (occ O * B).derivative.derivative.eval y :=
    congrArg (fun Q : ℂ[X] => Q.derivative.derivative.eval y) fac
  simp only [derivative_mul,derivative_add,eval_add,eval_mul,u,du,hd0,z,hf,eval_one,
    mul_zero,zero_mul,mul_one,add_zero,zero_add] at r
  exact d' (by linear_combination r / 2)
end XXZ.Step61.Fixed.Anchor

