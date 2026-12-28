import AnnalsGibbs.PVIIIFixed
import AnnalsGibbs.DVIIIResultLin
import AnnalsGibbs.EFamilyVII

/-! Weighted traces with the physical sites in descending order. Scaling
each local matrix before multiplying it keeps the finite product continuous
at the linear weights. Here n and m are independent. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear
open Complex Matrix Finset Filter
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open Step61.Site.Fusion
open Step61.Site.Fusion.Spin (EndSpace)
open Step61.Site.Fusion.Spin.Pass (Bits)
open Product.ScalarQuotient
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open Step61.Site.Fusion.Spin.Exchange
open Product.Rational (scaledL scaledL_ne scaledL_zero scaledL_cont)
variable {m n : ℕ} {z : ℂ}

theorem ordered_cont (m : ℕ) (v : ℂ) (l : List (Fin n)) :
    Continuous fun z => ordered (fun _ => scaledL m z v) l := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih =>
    simp only [ordered]
    refine Continuous.mul ?_ ih
    apply continuous_matrix
    intro q u
    simp only [atBit,Matrix.of_apply]
    apply continuous_finsetSum
    intro p _
    split
    · exact (scaledL_cont m _).matrix_elem _ _
    · exact continuous_const

theorem ordered_scale (m : ℕ) (hz : z ≠ 0) (v : ℂ) (l : List (Fin n)) :
    ordered (fun _ => scaledL m z v) l =
      (z⁻¹ ^ l.length) • ordered (fun _ => Spin.L m (z*I) (z*v)) l := by
  induction l with
  | nil => simp [ordered]
  | cons i l ih =>
    have hf (A : Local m) : atBit i (z⁻¹ • A) = z⁻¹ • atBit i A := by
      ext p q
      simp [atBit,mul_ite,Finset.mul_sum]
    rw [ordered,ordered,ih,scaledL_ne m hz,hf,smul_mul_assoc,mul_smul_comm,
      smul_smul,List.length_cons,pow_succ']

def traceRow (n m : ℕ) (A : Local m) (φ : ℝ) : Product.Physical n :=
  ∑ i : Fin (m+1), weight φ m i •
    Matrix.of fun x y => ordered (fun _ => A) (chain n) (i,x) (i,y)

def transferZ (n m : ℕ) (z v : ℂ) (φ : ℝ) := traceRow n m (scaledL m z v) φ

def T (n m : ℕ) (v : ℂ) (φ : ℝ) := traceRow n m (Product.Rational.L m I v) φ

theorem transfer_zero (n m : ℕ) (v : ℂ) (φ : ℝ) :
    transferZ n m 0 v φ = T n m v φ := by rw [transferZ,scaledL_zero,T]

theorem transfer_cont (n m : ℕ) (v : ℂ) (φ : ℝ) :
    Continuous fun z => transferZ n m z v φ := by
  unfold transferZ traceRow
  apply continuous_finsetSum
  intro i _
  apply continuous_matrix
  intro x y
  exact continuous_const.mul ((ordered_cont m v (chain n)).matrix_elem (i,x) (i,y))

theorem transfer_scale (n m : ℕ) (hz : z ≠ 0) (v : ℂ) (φ : ℝ) :
    transferZ n m z v φ = z⁻¹ ^ n • Twisted.T n m (z*I) (z*v) φ := by
  have h : (List.ofFn ((1 : Equiv.Perm (Fin n)) : Fin n → Fin n)).reverse = chain n :=
    congrArg List.reverse (List.ofFn_id _)
  simp only [transferZ,traceRow,ordered_scale m hz,show (chain n).length=n by simp [chain],
    Twisted.T,tauWeight,Finset.smul_sum,Spin.Pass.row,h]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_comm]
  rfl

theorem specialize {f g : ℂ → Product.Physical n} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ z, z ≠ 0 → f z = g z) : f 0 = g 0 := by
  ext x y
  exact Product.Rational.at_zero (hf.matrix_elem x y) (hg.matrix_elem x y)
    (Product.Rational.eventual_scale.mono fun t ht => congrArg (fun A => A x y) (h t ht.1))

theorem primitive_cont (n : ℕ) (v : ℂ) (φ : ℝ) :
    Continuous fun z => spinMatrix (Limit.perFull (chain n) z I (Q.twist φ) v) := by
  apply continuous_matrix
  intro i j
  have hr (a b : Bool) (x y : Word n) :
      Continuous fun z => Limit.row (chain n) z I v a b x y :=
    continuous_iff_continuousAt.mpr fun _ => (Limit.row_analytic (z:=id)
      (u:=fun _ => v) (Limit.s_analytic _ _) (Limit.s_analytic _ _)
      (Limit.s_analytic _ _) _ a b x y).continuousAt
  exact (hr false false _ _).add (continuous_const.mul (hr true true _ _))

theorem basic (n : ℕ) (v : ℂ) (φ : ℝ) :
    T n 1 v φ = spinMatrix (Limit.perFull (chain n) 0 I (Q.twist φ) v) := by
  rw [← transfer_zero]
  apply specialize (transfer_cont _ _ _ _) (primitive_cont n v φ)
  intro z hz
  rw [transfer_scale n 1 hz,Twisted.basic,per_full_scale hz,spin_smul,
    show (chain n).length=n by simp [chain]]

theorem s_cont (v : ℂ) : Continuous fun z => Limit.s z v :=
  continuous_iff_continuousAt.mpr fun _ => (Limit.s_analytic _ _).continuousAt

theorem trivial_trace (n : ℕ) (v : ℂ) (φ : ℝ) :
    T n 0 v φ = v ^ n • (1 : Product.Physical n) := by
  have h := specialize (transfer_cont n 0 v φ)
    (g:=fun z => Limit.s z v ^ n • (1 : Product.Physical n))
    (((s_cont v).pow n).smul continuous_const) (by
      intro z hz
      rw [transfer_scale n 0 hz,Twisted.T,tauWeight,Fin.sum_univ_one,row_zero,Limit.s_ne hz,
        weight,Fin.val_zero,pow_zero,one_smul,smul_smul,mul_pow])
  simpa only [transfer_zero,Limit.s_zero,id_eq] using h


/-- This identity concerns finite chains only. There is a single
extra twist on the quotient, just as in the original product. -/
theorem fusion (m n : ℕ) (v : ℂ) (φ : ℝ) :
    T n (m+1) v φ * T n 1 (v+((m+1:ℕ):ℂ)*I) φ =
      (v+((m+1:ℕ):ℂ)*I)^n • T n (m+2) v φ +
      (Q.twist φ * (v+((m+2:ℕ):ℂ)*I)^n) • T n m v φ := by
  let w (k : ℕ) := v + (k:ℂ)*I
  have h := specialize
    (f:=fun z => transferZ n (m+1) z v φ * transferZ n 1 z (w (m+1)) φ)
    (g:=fun z => Limit.s z (w (m+1))^n • transferZ n (m+2) z v φ +
      (Q.twist φ * Limit.s z (w (m+2))^n) • transferZ n m z v φ)
    ((transfer_cont n (m+1) v φ).mul (transfer_cont n 1 (w (m+1)) φ))
    ((((s_cont (w (m+1))).pow n).smul (transfer_cont n (m+2) v φ)).add
      (((continuous_const (y:=Q.twist φ)).mul ((s_cont (w (m+2))).pow n)).smul
        (transfer_cont n m v φ))) (by
      intro z hz
      have hw (k : ℕ) : z * w k = z*v + (k:ℂ)*(z*I) := by unfold w; ring
      simp only [transfer_scale n _ hz,
        Limit.s_ne hz,hw,mul_pow,smul_mul_assoc,mul_smul_comm,Twisted.fusion,smul_add,smul_smul]
      congr 2 <;> ring)
  simpa only [transfer_zero,Limit.s_zero,id_eq,w] using h

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.transfer_zero
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.transfer_scale
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.basic
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.trivial_trace
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.fusion
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear
end
