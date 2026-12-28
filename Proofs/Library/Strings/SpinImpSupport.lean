import StringsIX.SpinImpDiff
import StringsIX.SpinImpNormal

/-! Isolating the perturbation. The difference of the extra-site block
and the identity annihilates any zero-shift ordinary block on its right.
At first order it therefore suffices to differentiate the product of
these two factors. All the other sites, except the following neighbour,
contribute their diagonal Kronecker symbols. -/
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

def changeBlock (W : Q.Weights) (y : ℂ) (j k : Fin d) (a : ℂ) : Block :=
  sectionB W y a j k - delta j k • (1:Block)

theorem regular_change (W : Q.Weights) (y : ℂ) (j k : Fin d) :
    Regular (changeBlock W y j k) :=
  (regular_B W y j k).difference (regular_constant _)

theorem vanishing_change (hW : Physical W) (hy : Good W d y)
    (j k : Fin d) (p q : Bool) :
    changeBlock W y j k 0 * sectionK W 0 p q = 0 := by
  rw [changeBlock,sub_mul,contract (extra_sing hW hy j k),Matrix.smul_mul,one_mul]
  exact sub_self _

theorem mark_change (W : Q.Weights) (y : ℂ) (j k : Fin d)
    {A : ℂ → Block} (hA : Regular A) :
    mark (fun a => sectionB W y a j k * A a) - delta j k * mark A =
      mark (fun a => changeBlock W y j k a * A a) := by
  have h := ((regular_B W y j k).mul hA).mark_has.differentiableAt.hasDerivAt
  have h' := hA.mark_has.differentiableAt.hasDerivAt.const_mul (delta j k)
  have he (a : ℂ) : Matrix.trace (changeBlock W y j k a * A a) =
      Matrix.trace (sectionB W y a j k * A a) - delta j k * Matrix.trace (A a) := by
    rw [changeBlock,sub_mul,Matrix.smul_mul,one_mul,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul]
  unfold mark
  simp only [he]
  exact (h.fun_sub h').deriv.symm

/-- A fixed (2 × d × 2)-dimensional matrix, independent of chain length.
The arguments are the spins at the last site, the extra site and the first. -/
abbrev Edge (d : ℕ) := Bool × Fin d × Bool

def perturbation (W : Q.Weights) (y : ℂ) : Matrix (Edge d) (Edge d) ℂ :=
  Matrix.of fun x u =>
    2 * W.s W.η * Matrix.trace
      (dot (fun a => changeBlock W y x.2.1 u.2.1 a * sectionK W a x.1 u.1) *
        sectionK W 0 x.2.2 u.2.2)

def ends (i j : Fin R) (x : Basis R d) : Edge d := (x.1 i,x.2,x.1 j)

theorem edge_derivative (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hy : Good W d y) (x u : Basis R d) (i j : Fin R) (l : List (Fin R)) :
    2 * W.s W.η * mark (fun a => changeBlock W y x.2 u.2 a *
      line W a x.1 u.1 (i::(l++[j]))) =
    same x.1 u.1 l * perturbation W y (ends i j x) (ends i j u) := by
  simp only [line_cons,←Matrix.mul_assoc]
  have h := (regular_change W y x.2 u.2).mul (regular_K W (x.1 i) (u.1 i))
  rw [h.left_zero (regular_line W x.1 u.1 (l++[j])) (vanishing_change hW hy _ _ _ _),
    final_factor hW hw,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  rw [perturbation,Matrix.of_apply]
  unfold ends
  rw [mul_left_comm]

def ordinaryJ (W : Q.Weights) : Matrix (Spins R) (Spins R) ℂ :=
  Matrix.of fun x u => 2 * W.s W.η * mark (fun a => line W a x u (List.finRange R).reverse)

theorem local_change (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hy : Good W d y) (x u : Basis R d) {i j : Fin R} {l : List (Fin R)}
    (hl : (List.finRange R).reverse = i::(l++[j])) :
    J W y x u = ordinaryJ W x.1 u.1 * delta x.2 u.2 +
      same x.1 u.1 l * perturbation W y (ends i j x) (ends i j u) := by
  have he := edge_derivative hW hw hy x u i j l
  rw [←hl,←mark_change W y x.2 u.2 (regular_line W x.1 u.1 (List.finRange R).reverse)] at he
  rw [J,Matrix.of_apply,(transfer_has W y x u).deriv,ordinaryJ,Matrix.of_apply,←he]
  ring

def interior (R : ℕ) : List (Fin (R+2)) :=
  ((List.finRange R).map (fun i => i.succ.castSucc)).reverse

theorem split_chain (R : ℕ) :
    (List.finRange (R+2)).reverse = Fin.last (R+1)::(interior R++[0]) := by
  rw [List.finRange_succ_last,List.finRange_succ (n:=R),List.map_cons,List.map_map,
    List.reverse_append,List.reverse_cons,List.reverse_cons]
  rfl

theorem only_neighbours (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hy : Good W d y) (x u : Basis (R+2) d) :
    J W y x u = ordinaryJ W x.1 u.1 * delta x.2 u.2 +
      (if ∀ i ∈ interior R, x.1 i = u.1 i then 1 else 0) *
      perturbation W y (ends (Fin.last (R+1)) 0 x) (ends (Fin.last (R+1)) 0 u) := by
  rw [local_change hW hw hy x u (split_chain R),same_iff]

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.vanishing_change
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.mark_change
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.edge_derivative
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.local_change
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.split_chain
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.only_neighbours
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
end
