import StringsIX.ReturnIXPass
import StringsIX.ReturnIXInterior

/-! Multiplication on the right by the tensor power of D removes the
endpoint signs outside a return. Each matrix element is a sum over
the contiguous subwords of the given physical pass. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Complex Filter Matrix
open scoped Topology
set_option maxHeartbeats 470000
variable (c : Model)
open XXZ.StringsIX.Returns
variable {n : ℕ}

def delta (xy : Letter) : ℂ := if xy.1 = xy.2 then 1 else 0
def inputD (a : Bool) (xy : Letter) := c.spinSign a xy.2
def Eword (a : Bool) := Returns.E c.localBlock (c.terminal a) (c.terminal (!a))
def Oword (a : Bool) (w : List Letter) := c.Eword a w * Returns.scalar (c.inputD a) w

def Eop (a : Bool) (n : ℕ) : Product.Physical n :=
  Matrix.of fun x y => c.Eword a (letters 1 x y)
def O (a : Bool) (n : ℕ) : Product.Physical n :=
  Matrix.of fun x y => c.Oword a (letters 1 x y)

theorem O_matrix (a : Bool) (n : ℕ) : c.O a n = c.Eop a n * c.diagonalD a n := by
  ext x y
  rw [O,Eop,diagonalD,Matrix.mul_diagonal,Matrix.of_apply,Matrix.of_apply,Oword,scalar_letters]
  rfl

theorem cancel_sign (a : Bool) (w : List Letter) :
    Returns.scalar (c.stay a) w * Returns.scalar (c.inputD a) w =
      Returns.scalar delta w := by
  induction w with
  | nil => simp [scalar_nil]
  | cons x w ih =>
    rw [scalar_cons,scalar_cons,scalar_cons,mul_mul_mul_comm,ih]
    have h : c.stay a x*c.inputD a x = delta x := by
      by_cases he : x.1 = x.2
      · simp [stay,inputD,delta,he,c.spinSign_sq]
      simp [stay,inputD,delta,he]
    rw [h]

theorem split_scalar (d : Letter → ℂ) (w : List Letter) (i l : ℕ) :
    Returns.scalar d w =
      Returns.scalar d (w.take i) * (Returns.scalar d ((w.drop i).take l) *
      Returns.scalar d ((w.drop i).drop l)) := by
  rw [← scalar_append,List.take_append_drop,← scalar_append,List.take_append_drop]

def returnSum (a : Bool) (w : List Letter) :=
  ∑ i ∈ Finset.range w.length, ∑ k ∈ Finset.range (w.drop i).length,
    Returns.scalar delta (w.take i) * c.Oword a ((w.drop i).take (k+1)) *
      Returns.scalar delta ((w.drop i).drop (k+1))

def returnOp (a : Bool) (π : Equiv.Perm (Fin n)) : Product.Physical n :=
  Matrix.of fun x y => c.returnSum a (letters π x y)

theorem translated_sign (a : Bool) (w : List Letter) :
    translated c.localBlock (c.terminal a) (c.terminal (!a)) (c.stay a) w *
      Returns.scalar (c.inputD a) w = c.returnSum a w := by
  rw [translated,returnSum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fromSite,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [split_scalar (c.inputD a) w i (k+1),← c.cancel_sign a,← c.cancel_sign a
    ((w.drop i).drop (k+1)),Oword,Eword]
  ring

theorem smoothBlock : Smooth c.localBlock :=
  fun xy i j => (c.a_local xy i j).differentiableAt

theorem diff_pass (π : Equiv.Perm (Fin n)) (i j : c.Height) (x y : Bits n) :
    DifferentiableAt ℂ (fun κ => c.normPass π i j κ x y) 0 := by
  simp only [pass_entry]
  exact c.smoothBlock.diff_product (letters π x y) i j

theorem pass_returns (a : Bool) (π : Equiv.Perm (Fin n)) :
    derivM (c.normPass π (c.terminal a) (c.terminal a)) * c.diagonalD a n =
      c.returnOp a π := by
  ext x y
  rw [diagonalD,Matrix.mul_diagonal,returnOp,Matrix.of_apply]
  have ht : c.bitSign a y = Returns.scalar (c.inputD a) (letters π x y) := by
    rw [scalar_letters]; rfl
  rw [ht,← c.translated_sign,← derivative_returns c.smoothBlock
    (show EndRow (origin c.localBlock) (c.terminal a) (c.stay a) from c.end_row a)
    (show EndRow (origin c.localBlock) (c.terminal (!a)) (c.stay (!a)) from c.end_row (!a))
    (c.terminal_ne a)]
  simp only [derivM,pass_entry,Returns.product]

def middle : c.Height := ⟨1,Nat.succ_lt_succ c.hs⟩

theorem middle_ne (a : Bool) : c.middle ≠ c.terminal a := by
  have hs := c.two_le
  intro he
  have h := congrArg Fin.val he
  cases a <;> simp [middle,terminal] at h
  omega

theorem E_two (hs : c.s = 2) (a : Bool) (x y : Letter) (w : List Letter) :
    c.Eword a (x::(w++[y])) =
      derivM (c.localBlock x) (c.terminal a) c.middle *
        Returns.scalar (fun z => c.localBlock z 0 c.middle c.middle) w *
        c.localBlock y 0 c.middle (c.terminal a) := by
  have hu (i : c.Height) (h : i ≠ c.terminal a) (h' : i ≠ c.terminal (!a)) :
      i = c.middle := by
    apply Fin.ext
    have h0 := i.isLt
    have hn := (fun hh => h (Fin.ext hh) : i.val ≠ (c.terminal a).val)
    have hn' := (fun hh => h' (Fin.ext hh) : i.val ≠ (c.terminal (!a)).val)
    change i.val = 1
    cases a
    · change i.val ≠ 0 at hn
      change i.val ≠ c.s at hn'
      omega
    change i.val ≠ c.s at hn
    change i.val ≠ 0 at hn'
    omega
  exact unique_height ⟨c.middle_ne a,c.middle_ne (!a)⟩ hu (origin c.localBlock)
    (derivM (c.localBlock x)) w y (c.terminal a) (c.terminal a)

#print axioms XXZ.StringsIX.Resonance.Model.O_matrix
#print axioms XXZ.StringsIX.Resonance.Model.diff_pass
#print axioms XXZ.StringsIX.Resonance.Model.pass_returns
#print axioms XXZ.StringsIX.Resonance.Model.E_two
end XXZ.StringsIX.Resonance.Model
end
