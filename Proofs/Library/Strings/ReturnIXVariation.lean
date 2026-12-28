import StringsIX.ReturnIXList

/-! Differentiate the pass one site at a time. Once the output
endpoint has been fixed, the derivative at the first matrix of a
return is followed, in multiplication order, by interior rows. -/
noncomputable section
namespace XXZ.StringsIX.Returns
open Complex Filter Matrix
open scoped Topology
set_option maxHeartbeats 410000
open Resonance
variable {ι X : Type} [Fintype ι] [DecidableEq ι]

def origin (U : X → ℂ → Sq ι) (x : X) := U x 0
def product (U : X → ℂ → Sq ι) (w : List X) (z : ℂ) :=
  run (fun x => U x z) w

def Smooth (U : X → ℂ → Sq ι) : Prop :=
  ∀ x i j, DifferentiableAt ℂ (fun z => U x z i j) 0

variable {U : X → ℂ → Sq ι} {a b : ι} {d e : X → ℂ}

omit [DecidableEq ι] in
theorem mul_deriv {A B : ℂ → Sq ι}
    (ha : ∀ i j, DifferentiableAt ℂ (fun z => A z i j) 0)
    (hb : ∀ i j, DifferentiableAt ℂ (fun z => B z i j) 0) (i j : ι) :
    HasDerivAt (fun z => (A z * B z) i j) ((derivM A * B 0 + A 0 * derivM B) i j) 0 := by
  have h := HasDerivAt.fun_sum (u:=Finset.univ)
    (fun k _ => (ha i k).hasDerivAt.mul (hb k j).hasDerivAt)
  simp only [Finset.sum_add_distrib] at h
  exact h

theorem Smooth.diff_product (hu : Smooth U) (w : List X) (i j : ι) :
    DifferentiableAt ℂ (fun z => Returns.product U w z i j) 0 := by
  induction w generalizing i j with
  | nil => exact differentiableAt_const _
  | cons x w ih =>
    exact (mul_deriv (A:=U x) (B:=Returns.product U w) (hu x) ih i j).differentiableAt

theorem Smooth.derivative (hu : Smooth U) (x : X) (w : List X) :
    derivM (product U (x::w)) =
      derivM (U x) * run (origin U) w + origin U x * derivM (product U w) := by
  ext i j
  exact (mul_deriv (A:=U x) (B:=product U w) (hu x) (hu.diff_product w) i j).deriv

def E (U : X → ℂ → Sq ι) (a b : ι) (w : List X) : ℂ :=
  match w with
  | [] => 0
  | x::v => (derivM (U x) * run (inside a b (origin U)) v) a a

theorem E_one (x : X) : E U a b [x] = derivM (U x) a a := by
  simp [E,run_nil]

def fromSite (U : X → ℂ → Sq ι) (a b : ι) (d : X → ℂ) (w : List X) :=
  ∑ k ∈ Finset.range w.length, E U a b (w.take (k+1)) * scalar d (w.drop (k+1))

def translated (U : X → ℂ → Sq ι) (a b : ι) (d : X → ℂ) (w : List X) :=
  ∑ i ∈ Finset.range w.length, scalar d (w.take i) * fromSite U a b d (w.drop i)

theorem fromSite_cons (ha : EndRow (origin U) a d) (hb : EndRow (origin U) b e)
    (hab : b ≠ a) (x : X) (w : List X) :
    fromSite U a b d (x::w) = (derivM (U x) * run (origin U) w) a a := by
  rw [expand_prefix ha hb hab,fromSite]
  simp only [List.length_cons,List.take_succ_cons,List.drop_succ_cons,E]

theorem translated_cons (U : X → ℂ → Sq ι) (a b : ι) (d : X → ℂ) (x : X) (w : List X) :
    translated U a b d (x::w) = fromSite U a b d (x::w) + d x * translated U a b d w := by
  rw [translated,List.length_cons,Finset.sum_range_succ',translated,Finset.mul_sum]
  simp only [List.take_succ_cons,List.drop_succ_cons,List.take_zero,List.drop_zero,
    scalar_cons,scalar_nil,one_mul,mul_assoc]
  rw [add_comm]

theorem derivative_returns (hu : Smooth U) (ha : EndRow (origin U) a d)
    (hb : EndRow (origin U) b e) (hab : b ≠ a) (w : List X) :
    derivM (product U w) a a = translated U a b d w := by
  induction w with
  | nil =>
    change deriv (fun _ : ℂ => (1 : Sq ι) a a) 0 = _
    simp [translated]
  | cons x w ih =>
    rw [hu.derivative,Matrix.add_apply,ha.mul,ih,translated_cons,fromSite_cons ha hb hab]

#print axioms XXZ.StringsIX.Returns.Smooth.derivative
#print axioms XXZ.StringsIX.Returns.E_one
#print axioms XXZ.StringsIX.Returns.derivative_returns
end XXZ.StringsIX.Returns
end
