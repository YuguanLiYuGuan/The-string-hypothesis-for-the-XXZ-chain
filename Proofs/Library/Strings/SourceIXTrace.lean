import StringsIX.SourceIXRLL

/-! The twisted traces commute for any two auxiliary weights shared by the two traces. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Exchange
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Ends QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 1100000

variable (c : Resonance.Model) {n : ℕ}


open Q.Generic.ABA Matrix
variable {ι : Type} [Fintype ι]
  {η z : ℂ} {P Q : Bool → Bool → Matrix ι ι ℂ}

theorem same_aux (h : relation η z P Q) (ha : sinh (z+η) ≠ 0) (x : Bool) :
    P x x * Q x x = Q x x * P x x := by
  have k := h x x x x
  conv_rhs at k => enter [2,i,2,j]; rw [transpose_R]
  simp only [by_entries,eq_self,ite_true] at k
  ext i j
  have e := congrArg (fun m : Matrix ι ι ℂ => m i j) k
  simp only [Matrix.smul_apply,smul_eq_mul] at e
  exact mul_left_cancel₀ ha e

theorem other_aux (h : relation η z P Q) (h₀ : sinh z ^ 2 - sinh η ^ 2 ≠ 0) :
    P false false * Q true true + P true true * Q false false =
      Q true true * P false false + Q false false * P true true := by
  ext i j
  have k (x y a b : Bool) := congrArg (fun m : Matrix ι ι ℂ => m i j) (h x y a b)
  have p := k false true false true
  have q := k true false true false
  have r := k false true true false
  have s := k true false false true
  simp [R,Matrix.smul_apply] at p q r s
  simp only [Matrix.add_apply]
  apply mul_left_cancel₀ h₀
  linear_combination sinh z * p + sinh z * q - sinh η * r - sinh η * s

def weighted (w : Bool → ℂ) (P : Bool → Bool → Matrix ι ι ℂ) :=
    ∑ i : Bool, w i • P i i

theorem commute (h : relation η z P Q) (ha : sinh (z+η) ≠ 0)
    (h₀ : sinh z ^ 2 - sinh η ^ 2 ≠ 0) (w : Bool → ℂ) :
    Commute (weighted w P) (weighted w Q) := by
  change weighted w P * weighted w Q = _
  simp only [weighted,Fintype.sum_bool,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_add,smul_smul,
    same_aux h ha]
  have m := congrArg (fun t => (w true * w false) • t) (other_aux h h₀)
  simp only [smul_add] at m
  rw [mul_comm (w false) (w true)]
  rw [show ∀ (a b c d : Matrix ι ι ℂ), a + b + (c + d) = a + (b+c) + d by intros; abel]
  rw [m]
  abel

#print axioms same_aux
#print axioms other_aux
#print axioms commute
end XXZ.StringsIX.Highest.Exchange
end
