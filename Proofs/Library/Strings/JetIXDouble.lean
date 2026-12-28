import StringsIX.JetIXGate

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
def off (W : Q.Weights) (m : ℕ) (i : Bool) := -((m+1:ℕ):ℂ)*W.η/2 +
    if i then 0 else W.η

def leading (W : Q.Weights) (A : ℂ) (m j : ℕ) (x : Pair) :=
  weight W A m j (x false) (off W m false) *
  weight W A m j (x true) (off W m true)

def gates (W : Q.Weights) (A : ℂ) (m : ℕ) (X : Aux Bool) (r : ℝ) (a : ℂ) :=
  let v := (-along A r - (m+1:ℕ)*W.η)/2
  localAction W.s m W.η (v+W.η+a/4) false
    (localAction W.s m W.η (v-a/4) true X)

theorem scaleX (W : Q.Weights) (m : ℕ) (w c : ℂ) (i : Bool) (X : Aux Bool) :
    localAction W.s m W.η w i (c • X) = c • localAction W.s m W.η w i X := by
  funext j x
  simp only [localAction,Pi.smul_apply,smul_eq_mul]
  split <;> split <;> ring

theorem both (ha : A ≠ 0) (he : W.s = s A) (m : ℕ) (X : Aux Bool)
    (j : ℕ) (x : Pair) :
    Jet (fun r a => damping A r ^ 2 * gates W A m X r a j x)
      (leading W A m j x * X j x) 0 := by
  let v (j : ℕ) (x : Pair) := weight W A m j (x true) (off W m true) * X j x
  let e (j : ℕ) (x : Pair) := weight W A m j (x true) (off W m true) *
      (-A * (-1/4)) * X j x
  let U (r : ℝ) (a : ℂ) := damping A r • localAction W.s m W.η
    (-along A r/2 + (off W m true + (-1/4)*a)) true X
  have h (i : ℕ) (u : Pair) : Jet (fun r a => U r a i u) (v i u) (e i u) := by
    have hp := gate ha he m true (off W m true) (-1/4) (fun _ _ => X) X 0
      (fun k p => constant (X k p)) i u
    simpa only [U,v,e,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mul_zero,add_zero] using hp
  refine (gate ha he m false (off W m false) (1/4) U v e h j x).adjust ?_ ?_ ?_
  · intro r a
    unfold U gates
    rw [scaleX,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,pow_two,mul_assoc]
    have hf : -along A r/2 + (off W m false + (1/4)*a) =
        (-along A r - (m+1:ℕ)*W.η)/2 + W.η + a/4 := by simp [off];ring
    have ht : -along A r/2 + (off W m true + (-1/4)*a) =
        (-along A r - (m+1:ℕ)*W.η)/2 - a/4 := by simp [off];ring
    rw [hf,ht]
  · simp only [leading,v,mul_assoc]
  · unfold v e
    ring

#print axioms both
end Charge.Fast
end XXZ.AnnalsGibbs.Distinct.ColumnTrace
end
