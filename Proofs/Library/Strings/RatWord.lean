import AnnalsGibbs.DVIIIResultLin
import AnnalsGibbs.PVIIITrace

/-! For the quotient trace use unnormalised words until after taking the
finite-dimensional limit. No inverse of a vanishing weight occurs at zero. -/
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
open Product.Rational (scaledL scaledL_ne scaledL_zero scaledL_cont)
open Step61.Site.Fusion.Spin (spinLift)
open Step61.Site.Fusion.Spin.Pass (words)
variable {m n : ℕ} {z : ℂ}

def siteZ (z v : ℂ) (a b : Bool) (A : EndSpace m) : EndSpace m :=
  Matrix.of fun i j =>
    (scaledL m z (v+I) * spinLift A * (-scaledL m z (-v-m*I))) (i,a) (j,b)

theorem site_cont (v : ℂ) (a b : Bool) {A : ℂ → EndSpace m} (ha : Continuous A) :
    Continuous fun z => siteZ z v a b (A z) := by
  have hl : Continuous fun z => spinLift (A z) := by
    apply continuous_matrix
    intro i j
    simp only [spinLift,Matrix.of_apply]
    split
    · exact ha.matrix_elem _ _
    · exact continuous_const
  apply continuous_matrix
  intro i j
  exact (((scaledL_cont m (v+I)).mul hl).mul (scaledL_cont m (-v-m*I)).neg).matrix_elem _ _

theorem site_zero (v : ℂ) (a b : Bool) (A : EndSpace m) :
    siteZ 0 v a b A = Product.Rational.site m I v a b A := by
  rw [siteZ,scaledL_zero,scaledL_zero]
  rfl

theorem site_scale (hz : z ≠ 0) (v : ℂ) (a b : Bool) (A : EndSpace m) :
    siteZ z v a b A = (z⁻¹*z⁻¹) • Paper117B.Periodic.site m (z*I) (z*v) a b A := by
  rw [siteZ,scaledL_ne _ hz,scaledL_ne _ hz,mul_add,
    show z*(-v-m*I) = -(z*v)-m*(z*I) by ring,
    ← smul_neg,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul]
  rfl

def wordZ (m : ℕ) (z v : ℂ) {n : ℕ} : Bits n → Bits n → EndSpace m → EndSpace m :=
  Nat.rec (motive:=fun k => Bits k → Bits k → EndSpace m → EndSpace m)
    (fun _ _ A => A)
    (fun k ih x y A => ih (Fin.tail x : Bits k) (Fin.tail y) (siteZ z v (x 0) (y 0) A)) n

@[simp] theorem wordZ_nil (z v : ℂ) (x y : Bits 0) (A : EndSpace m) :
    wordZ m z v x y A = A := rfl

@[simp] theorem wordZ_step (z v : ℂ) (x y : Bits (n+1)) (A : EndSpace m) :
    wordZ m z v x y A =
      wordZ m z v (Fin.tail x : Bits n) (Fin.tail y) (siteZ z v (x 0) (y 0) A) := rfl

theorem word_cont (v : ℂ) (x y : Bits n) {A : ℂ → EndSpace m} (ha : Continuous A) :
    Continuous fun z => wordZ m z v x y (A z) := by
  induction n generalizing A with
  | zero => exact ha
  | succ n ih =>
    simp only [wordZ_step]
    exact ih _ _ (site_cont _ _ _ ha)

theorem word_zero (v : ℂ) (x y : Bits n) (A : EndSpace m) :
    wordZ m 0 v x y A = Product.Rational.word m I v x y A := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    rw [wordZ_step,site_zero,ih]
    rfl

theorem word_scale (hz : z ≠ 0) (v : ℂ) (x y : Bits n) (A : EndSpace m) :
    wordZ m z v x y A = (z⁻¹*z⁻¹)^n • Paper117B.Periodic.word m (z*I) (z*v) x y A := by
  induction n generalizing A with
  | zero => simp [wordZ_nil,Paper117B.Periodic.word]
  | succ n ih =>
    rw [wordZ_step,site_scale hz,ih,map_smul,smul_smul,← pow_succ,Paper117B.Periodic.word]
    rfl

def diagonalZ (n m : ℕ) (z v : ℂ) (i : Coord m) : Product.Physical n :=
  Matrix.of fun x y => coords m (wordZ m z v (words 1 x) (words 1 y) (unit i)) i

theorem diagonal_cont (n m : ℕ) (v : ℂ) (i : Coord m) :
    Continuous fun z => diagonalZ n m z v i := by
  apply continuous_matrix
  intro x y
  have hw := word_cont v (words 1 x) (words 1 y) (continuous_const (y:=unit i))
  simp only [diagonalZ,Matrix.of_apply,coords,LinearMap.coe_mk,AddHom.coe_mk]
  apply Continuous.sub (hw.matrix_elem _ _)
  split
  · exact hw.matrix_elem _ _
  · exact continuous_const

theorem diagonal_zero (n m : ℕ) (v : ℂ) (i : Coord m) :
    ((Product.Rational.scalar m I v)^n)⁻¹ • diagonalZ n m 0 v i =
      Product.Rational.entry m I v (1 : Equiv.Perm (Fin n)) i i := by
  ext x y
  simp only [diagonalZ,Product.Rational.entry,Product.Rational.action,Matrix.of_apply,
    Matrix.smul_apply,word_zero,map_smul,Pi.smul_apply]

theorem diagonal_scale (n m : ℕ) (hz : z ≠ 0) (v : ℂ) (i : Coord m) :
    (Spin.scalar m (z*I) (z*v)^n)⁻¹ • diagonalZ n m z v i =
      (z⁻¹*z⁻¹)^n • entry m (z*I) (z*v) (1 : Equiv.Perm (Fin n)) i i := by
  ext x y
  simp only [diagonalZ,Product.ScalarQuotient.entry,Product.action,Matrix.of_apply,
    Matrix.smul_apply,word_scale hz,map_smul,Pi.smul_apply]
  rw [smul_comm]

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.wordZ
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.wordZ_step
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.word_cont
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.word_zero
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.word_scale
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.diagonal_zero
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.diagonal_scale
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear
end
