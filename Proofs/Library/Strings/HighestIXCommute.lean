import StringsIX.HighestIXScalars

/-! Relations between elementary spin matrices and the two
diagonal height matrices. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion
set_option maxHeartbeats 600000

variable (c : Resonance.Model)

def Z : Mat c.s := Matrix.diagonal fun i : Fin c.s => exp (i.val*c.eta 0)
def W : Mat c.s := Matrix.diagonal fun i : Fin c.s => exp (-(i.val*c.eta 0))
def B : Mat c.s := step c 0 0 false true
def r (x : Bool) := if x then (1:ℂ) else q c
def t (x : Bool) := if x then q c else (1:ℂ)
def w (x : Bool) := if x then qt c 0 else 0

theorem one_step (e v : ℂ) : step c e v false true = B c := by
  ext i k
  rw [B,b,b]

theorem za (e v : ℂ) (x : Bool) :
    step c e v x false * Z c = t c x • (Z c * step c e v x false) := by
  cases x
  · rw [a,Z, Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    simp [t,mul_comm]
  ext i k
  rw [Z,Matrix.mul_diagonal,Matrix.smul_apply,Matrix.diagonal_mul,lower]
  by_cases hi : k.val=i.val+1
  · rw [ite_eq_left hi,hi]
    simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,exp_add,t,ite_true,q,smul_eq_mul]
    ring
  simp [hi]

theorem zb (e v : ℂ) (x : Bool) :
    q c • (step c e v x true * Z c) = t c x • (Z c * step c e v x true) := by
  cases x
  · ext i k
    rw [Z,Matrix.smul_apply,Matrix.smul_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,b]
    by_cases hi : i.val=k.val+1
    · rw [ite_eq_left hi,hi]
      simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,exp_add,t,Bool.false_eq_true,
        ite_false,q,smul_eq_mul]
      ring
    simp [hi]
  rw [d,Z, Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  simp [t,mul_comm]

theorem wa (e v : ℂ) (x : Bool) :
    q c • (step c e v x false * W c) = r c x • (W c * step c e v x false) := by
  cases x
  · rw [a,W,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    simp [r,mul_comm]
  ext i k
  rw [W,Matrix.smul_apply,Matrix.smul_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,lower]
  by_cases hi : k.val=i.val+1
  · rw [ite_eq_left hi,hi]
    simp only [Nat.cast_add,Nat.cast_one,r,ite_true,q,smul_eq_mul]
    rw [mul_left_comm,← exp_add,show c.eta 0 + -(((i.val:ℂ)+1)*c.eta 0) = -(i.val*c.eta 0) by ring]
    ring
  simp [hi]

theorem wb (e v : ℂ) (x : Bool) :
    step c e v x true * W c = r c x • (W c * step c e v x true) := by
  cases x
  · ext i k
    rw [W,Matrix.smul_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,b]
    by_cases hi : i.val=k.val+1
    · rw [ite_eq_left hi,hi]
      simp only [Nat.cast_add,Nat.cast_one,r,Bool.false_eq_true,ite_false,q,smul_eq_mul]
      rw [← mul_assoc,← exp_add,show c.eta 0 + -(((k.val:ℂ)+1)*c.eta 0) = -(k.val*c.eta 0) by ring]
      ring
    simp [hi]
  rw [d,W, Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  simp [r,mul_comm]

#print axioms za
#print axioms zb
#print axioms wa
#print axioms wb
end XXZ.StringsIX.Highest.Ends
end
