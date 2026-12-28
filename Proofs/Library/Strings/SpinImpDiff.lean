import StringsIX.SpinImpSlice

/-! Differentiate the four-dimensional auxiliary blocks entrywise.
Only the scalar product rule is required, so the first differentiated
factor retains its place in the ordered product. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open Bethe
variable {R d : ℕ} {W : Q.Weights} {y : ℂ}
open Matrix

def Regular (A : ℂ → Block) := ∀ x u, DifferentiableAt ℂ (fun a => A a x u) 0
def dot (A : ℂ → Block) : Block := Matrix.of fun x u => deriv (fun a => A a x u) 0
def mark (A : ℂ → Block) := deriv (fun a => Matrix.trace (A a)) 0

variable {A C : ℂ → Block}
theorem regular_constant (M : Block) : Regular (fun _ => M) := fun _ _ => differentiableAt_const _

theorem Regular.has (ha : Regular A) (x u : Pair) :
    HasDerivAt (fun a => A a x u) (dot A x u) 0 := (ha x u).hasDerivAt

theorem Regular.sum (ha : Regular A) (hc : Regular C) : Regular (fun a => A a + C a) :=
  fun x u => (ha x u).add (hc x u)

theorem Regular.difference (ha : Regular A) (hc : Regular C) : Regular (fun a => A a - C a) :=
  fun x u => (ha x u).sub (hc x u)

theorem Regular.mul_has (ha : Regular A) (hc : Regular C) (x u : Pair) :
    HasDerivAt (fun a => (A a * C a) x u)
      ((dot A * C 0 + A 0 * dot C) x u) 0 := by
  simp only [Matrix.add_apply,Matrix.mul_apply,←Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (ha.has x i).fun_mul (hc.has i u)

theorem Regular.mul (ha : Regular A) (hc : Regular C) : Regular (fun a => A a * C a) :=
  fun x u => (ha.mul_has hc x u).differentiableAt

theorem Regular.dot_mul (ha : Regular A) (hc : Regular C) :
    dot (fun a => A a * C a) = dot A * C 0 + A 0 * dot C := by
  ext x u
  exact (ha.mul_has hc x u).deriv

theorem Regular.mark_has (ha : Regular A) :
    HasDerivAt (fun a => Matrix.trace (A a)) (Matrix.trace (dot A)) 0 :=
  HasDerivAt.fun_sum (u:=univ) (A:=fun i a => A a i i) (A':=fun i => dot A i i)
    (fun i _ => ha.has i i)

theorem Regular.mark_eq (ha : Regular A) : mark A = Matrix.trace (dot A) :=
  ha.mark_has.deriv

theorem Regular.mark_mul (ha : Regular A) (hc : Regular C) :
    mark (fun a => A a * C a) = Matrix.trace (dot A * C 0) + Matrix.trace (A 0 * dot C) := by
  rw [(ha.mul hc).mark_eq,ha.dot_mul hc,Matrix.trace_add]

theorem Regular.left_zero (ha : Regular A) (hc : Regular C) (h : A 0 = 0) :
    mark (fun a => A a * C a) = Matrix.trace (dot A * C 0) := by
  rw [ha.mark_mul hc,h,zero_mul,Matrix.trace_zero,add_zero]

open Step61.Site.Fusion Step61.Site.Fusion.Spin in
theorem B_diff (W : Q.Weights) (m : ℕ) (y : ℂ) (j k : ℕ) (x u : Pair) (t : ℂ) :
    DifferentiableAt ℂ (B W m y j k x u) t := by
  let v := (-y-(m+1:ℕ)*W.η)/2
  let r := fun (a : ℂ) (i : Bool) => if i then v-a/4 else v+W.η+a/4
  have hr (i : Bool) : DifferentiableAt ℂ (fun a => r a i) t := by
    unfold r
    cases i <;> simp only [↓reduceIte,show (false = true) = False by simp] <;> fun_prop
  have hs (i : Bool) (l : ℕ) :
      DifferentiableAt ℂ (fun a => W.s (r a i+l*W.η)) t :=
    (W.deriv _).differentiableAt.comp t ((hr i).add_const _)
  suffices ∀ (l : List Bool) j x, DifferentiableAt ℂ
      (fun a => ordered W.s m W.η (r a) l (slot k (Pi.single u 1)) j x) t from
    (this [false,true] j x).div_const _
  intro l
  induction l with
  | nil => intro j x;exact differentiableAt_const _
  | cons i l ih =>
    intro j x
    change DifferentiableAt ℂ (fun a =>
      localAction W.s m W.η (r a i) i (ordered W.s m W.η (r a) l (slot k (Pi.single u 1))) j x) t
    unfold localAction
    split_ifs <;> first
      | exact ((hs _ _).mul (ih _ _)).add ((ih _ _).const_mul _)
      | exact ((hs _ _).mul (ih _ _)).add (differentiableAt_const _)

theorem regular_K (W : Q.Weights) (j k : Bool) :
    Regular (fun a => sectionK W a j k) :=
  fun x u => B_diff W 1 0 j.toNat k.toNat x u 0

theorem regular_B (W : Q.Weights) (y : ℂ) (j k : Fin d) :
    Regular (fun a => sectionB W y a j k) :=
  fun x u => B_diff W (d-1) y j.val k.val x u 0

theorem regular_line (W : Q.Weights) (x u : Spins R) (l : List (Fin R)) :
    Regular (fun a => line W a x u l) := by
  induction l with
  | nil => exact regular_constant 1
  | cons i l ih => exact (regular_K W (x i) (u i)).mul ih

theorem transfer_has (W : Q.Weights) (y : ℂ) (x u : Basis R d) :
    HasDerivAt (fun a => transfer W y a x u)
      (mark fun a => sectionB W y a x.2 u.2 * line W a x.1 u.1 (List.finRange R).reverse) 0 := by
  have h := (regular_B W y x.2 u.2).mul (regular_line W x.1 u.1 (List.finRange R).reverse)
  simp only [transfer_eq]
  exact h.mark_has.differentiableAt.hasDerivAt

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Regular.mul_has
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Regular.dot_mul
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Regular.mark_mul
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Regular.left_zero
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.B_diff
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.regular_line
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.transfer_has
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
end
