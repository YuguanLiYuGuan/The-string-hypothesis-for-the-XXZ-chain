import StringsIX.JetIXScale

noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.Pass
namespace Charge.Fast
variable {A : ℂ} {W : Q.Weights} {m : ℕ}
open Q.Generic.ABA.Limit (s)
def offset (m j : ℕ) (ε : Bool) (η : ℂ) : ℂ :=
  if ε then j * η else (m-j:ℕ)*η

def weight (W : Q.Weights) (A : ℂ) (m j : ℕ) (ε : Bool) (x : ℂ) :=
  Complex.exp (-A*(x+offset m j ε W.η))

theorem gate (ha : A ≠ 0) (he : W.s = s A) (m : ℕ) (i : Bool) (x y : ℂ)
    (X : ℝ → ℂ → Aux Bool) (v e : Aux Bool)
    (h : ∀ j u, Jet (fun r a => X r a j u) (v j u) (e j u)) (j : ℕ) (u : Pair) :
    Jet (fun r a => damping A r *
        localAction W.s m W.η (-along A r/2 + (x+y*a)) i (X r a) j u)
      (weight W A m j (u i) x * v j u)
      (weight W A m j (u i) x * (-A*y) * v j u + weight W A m j (u i) x * e j u) := by
  have hz (k : ℕ) (p : Pair) (c : ℂ) :
      Jet (fun r a => damping A r * (c * X r a k p)) 0 0 := by
    simpa using (vanishes (decay A)).mul ((constant c).mul (h k p))
  have hi (k : ℕ) (p : Pair) (c : ℂ) (P : Prop) [Decidable P] :
      Jet (fun r a => damping A r * (if P then c * X r a k p else 0)) 0 0 := by
    by_cases hP : P
    · simpa [hP] using hz k p c
    simp only [hP,ite_false,mul_zero]
    exact constant 0
  have hm := (shifted ha he (x+offset m j (u i) W.η) y).mul (h j u)
  cases hε : u i
  · refine (hm.add (hi (j-1) (Function.update u i true) (W.s (j*W.η)) (0 < j))).adjust ?_
      (by simp [hε,weight]) (by simp [hε,weight])
    intro r a
    simp only [localAction,hε,offset,Bool.false_eq_true,ite_false,mul_add,mul_assoc]
    rw [show -along A r/2 + (x + (m-j:ℕ)*W.η + y*a) =
      -along A r/2 + (x + y*a) + (m-j:ℕ)*W.η by ring]
  · refine (hm.add (hi (j+1) (Function.update u i false) (W.s ((m-j:ℕ)*W.η)) (j < m))).adjust ?_
      (by simp [hε,weight]) (by simp [hε,weight])
    intro r a
    simp only [localAction,hε,offset,ite_true,mul_add,mul_assoc]
    rw [show -along A r/2 + (x+j*W.η+y*a) = -along A r/2 + (x+y*a) + j*W.η by ring]

#print axioms gate
end Charge.Fast
end XXZ.AnnalsGibbs.Distinct.ColumnTrace
end
