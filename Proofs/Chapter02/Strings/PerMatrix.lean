import StringsIX.PerScalar

/-! Start with the actual sine L matrices. For each auxiliary dimension,
rotation of the spectral variables gives one factor of i per site. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig
open Complex Matrix Finset
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Exchange
open Product.Sine Product.ScalarQuotient
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000

variable {n m : ℕ}

def row (n m : ℕ) (η v : ℂ) (i j : Fin (m+1)) : Product.Physical n :=
  Matrix.of fun x y => ordered (fun _ => trigL m η v) (chain n) (i,x) (j,y)

def T (n m : ℕ) (η v : ℂ) (φ : ℝ) := ∑ i, weight φ m i • row n m η v i i

theorem ordered_mul_I (η v : ℂ) (l : List (Fin n)) (m : ℕ) :
    ordered (fun _ => trigL m (η*I) (v*I)) l =
      I^l.length • ordered (fun _ => Spin.L m η v) l := by
  have hs (i : Fin n) (A : Local m) : atBit i (I • A) = I • atBit i A := by
    ext q r
    simp only [atBit,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_ite,mul_zero]
  induction l with
  | nil => simp [ordered]
  | cons i l ih =>
    rw [ordered,ordered,ih,trigL_mul_I,hs,smul_mul_assoc,mul_smul_comm,
      smul_smul,List.length_cons,pow_succ']

theorem row_mul_I (η v : ℂ) (i j : Fin (m+1)) :
    row n m (η*I) (v*I) i j = I^n • Pass.row m η v 1 i j := by
  have hr : (List.ofFn ((1 : Equiv.Perm (Fin n)) : Fin n → Fin n)).reverse = chain n :=
    congrArg List.reverse (List.ofFn_id _)
  ext x y
  rw [row,Pass.row,Matrix.of_apply,Matrix.smul_apply,Matrix.of_apply,hr,ordered_mul_I,
    Matrix.smul_apply,show (chain n).length = n by simp [chain]]

theorem T_mul_I (n m : ℕ) (η v : ℂ) (φ : ℝ) :
    T n m (η*I) (v*I) φ = I^n • Twisted.T n m η v φ := by
  simp only [T,Twisted.T,tauWeight,row_mul_I,Finset.smul_sum,smul_comm _ (I^n)]

theorem rotate (z : ℂ) : -I*z*I = z := by
  rw [mul_right_comm,neg_mul,I_mul_I,neg_neg,one_mul]

theorem T_eq (n m : ℕ) (η v : ℂ) (φ : ℝ) :
    T n m η v φ = I^n • Twisted.T n m (-I*η) (-I*v) φ := by
  simpa only [rotate] using T_mul_I n m (-I*η) (-I*v) φ

theorem basic (n : ℕ) (η v : ℂ) (φ : ℝ) :
    T n 1 η v φ = spinMatrix (Limit.perFull (chain n) I η (Q.twist φ) v) := by
  have he : Limit.perFull (chain n) (-I) η (Q.twist φ) v =
      Limit.perFull (chain n) I η (Q.twist φ) v := by
    simp only [Limit.perFull,Limit.row_even]
  rw [← he,per_full_scale (neg_ne_zero.mpr I_ne_zero),spin_smul,inv_neg,inv_I,neg_neg,
    show (chain n).length = n by simp [chain],T_eq,Twisted.basic]

theorem zero (n : ℕ) (η v : ℂ) (φ : ℝ) :
    T n 0 η v φ = sin v ^ n • (1 : Product.Physical n) := by
  have he : sin v = I * sinh (-I*v) := by rw [← mul_comm (sinh _),← sin_mul_I,rotate]
  rw [T_eq,Twisted.T,tauWeight,Fin.sum_univ_one,row_zero,he,mul_pow]
  simp [weight,smul_smul]

theorem fusion (m n : ℕ) (η v : ℂ) (φ : ℝ) :
    T n (m+1) η v φ * T n 1 η (v+((m+1:ℕ):ℂ)*η) φ =
      sin (v+((m+1:ℕ):ℂ)*η)^n • T n (m+2) η v φ +
      (Q.twist φ * sin (v+((m+2:ℕ):ℂ)*η)^n) • T n m η v φ := by
  have hs (z : ℂ) : sin z = I * sinh (-I*z) := by rw [← mul_comm (sinh _),← sin_mul_I,rotate]
  have hu (j : ℕ) : -I*(v+j*η) = -I*v+j*(-I*η) := by ring
  simp only [T_eq,hs,hu,mul_pow]
  rw [smul_mul_assoc,mul_smul_comm,Twisted.fusion,smul_add,smul_add]
  congr 1 <;> simp only [smul_smul] <;> congr 1 <;> ring

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig.ordered_mul_I
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig.T_eq
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig.basic
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig.zero
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig.fusion
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig
end
