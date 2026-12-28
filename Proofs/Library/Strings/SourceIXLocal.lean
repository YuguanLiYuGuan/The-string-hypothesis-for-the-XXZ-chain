import StringsIX.SourceIXMixed

/-! The exchange equations for all sixteen pairs of auxiliary indices. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Exchange
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Ends QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 1100000

variable (c : Resonance.Model) {n : ℕ}


theorem straight (e u v : ℂ) (x y : Bool) :
    equation c e u v x y x y := by
  have h0 : step c e u x x * step c e v y y =
      step c e v y y * step c e u x x := by
    rw [diag, diag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [mul_comm]
  rw [equation,h0]
  split
  · rfl
  next h =>
    have hh : y = !x := by cases x <;> cases y <;> simp_all
    have h' : x = !y := by simp [hh]
    have hx : step c e u x y = step c e v x y := by rw [hh,off c e u v x]
    have hy : step c e u y x = step c e v y x := by rw [h',off c e u v y]
    rw [hx,hy]

theorem cross (e u v : ℂ) (x : Bool) :
    equation c e u v x x (!x) (!x) := by
  simp only [equation,eq_self,ite_true,off c e u v x]

theorem entries (e u v : ℂ) (x y a b : Bool) :
    equation c e u v x y a b := by
  cases x <;> cases y <;> cases a <;> cases b
  · exact straight c e u v false false
  · exact out1 c e u v false
  · exact out2 c e u v false
  · exact cross c e u v false
  · exact in2 c e u v true
  · exact straight c e u v false true
  · exact mixed c e u v false
  · exact in1 c e u v false
  · exact in1 c e u v true
  · exact mixed c e u v true
  · exact straight c e u v true false
  · exact in2 c e u v false
  · exact cross c e u v true
  · exact out2 c e u v true
  · exact out1 c e u v true
  · exact straight c e u v true true

#print axioms straight
#print axioms cross
#print axioms entries
end XXZ.StringsIX.Highest.Exchange
end
