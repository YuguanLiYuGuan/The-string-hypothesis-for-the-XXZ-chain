import StringsIX.HighestIXLocal
import Mathlib.Tactic.Module

/-! Prefix one output spin. The two input heights, j and j−1,
are combined *before* using the scalar addition identity. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion
set_option maxHeartbeats 2500000

variable (c : Resonance.Model)

def rhs (e v h u : ℂ) (J P Y : Mat c.s) :=
  h • (B c * J + exp v • (Z c * P) - (exp (v+e/2)*u) • (W c * Y))

def row (e v : ℂ) (x : Bool) (U V : Mat c.s) :=
  step c e v x false * U + step c e v x true * V

theorem combine (e v h : ℂ) (x : Bool) (j : ℕ) (J H P T Y : Mat c.s) :
    row c e v x (rhs c e (v+c.eta 0) h (qt c j) J P Y)
      (q c • rhs c e (v+c.eta 0) h (mlt c j) H T J) =
    rhs c e v (h*r c x) (qt c j) (row c e v x J H)
      (t c x^2 • row c e v x P T + w c x • row c e v false J H)
      (row c e v x Y J) := by
  have ha := congrArg (fun M => M * J) (hi c e v x)
  have hb := congrArg (fun M => M * H) (lo c e v x)
  have h1 := congrArg (fun M => M * P) (qa c e v x)
  have h2 := congrArg (fun M => M * T) (qb c e v x)
  have h3 := congrArg (fun M => M * Y) (wa c e v x)
  have h4 := congrArg (fun M => M * J) (wb c e v x)
  have h5 := congrArg (fun a => a • (W c * (step c e v x true * J))) (qt_next c j)
  have h6 : exp (v+c.eta 0+e/2)=exp (v+e/2)*q c := by
    rw [q,← exp_add];congr 1;ring
  have h7 : exp (v+c.eta 0)=exp v*q c := exp_add _ _
  simp only [row,rhs,h6,h7,Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul,
    smul_mul_assoc,mul_smul_comm,Matrix.mul_assoc] at ha hb h1 h2 h3 h4 h5 ⊢
  linear_combination (norm := module)
    h • ha + h • hb + (h*exp v) • h1 + (h*exp v) • h2 -
    (h*exp (v+e/2)*qt c j) • h3 -
    (h*exp (v+e/2)*q c^2*mlt c j) • h4 + (h*r c x*exp (v+e/2)) • h5

#print axioms combine
end XXZ.StringsIX.Highest.Ends
end
