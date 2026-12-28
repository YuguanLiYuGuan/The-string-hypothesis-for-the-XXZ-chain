import StringsIX.FreeIXCap
import StringsIX.FreeIXExchange
import StringsIX.ImpxIXFree

/-! The thermal row with its two ends disconnected. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cut
open Complex Finset Filter Matrix
open scoped Topology
set_option maxHeartbeats 1100000
variable {n R : ℕ}
open Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin
variable {W : Q.Weights}

open Gibbs Gibbs.Bond
def row (W : Q.Weights) (R : ℕ) (b : ℂ) :=
  Extra.openRow (cap W) R (sectionK W (displacement W b))

def gen (Δ : ℝ) (R : ℕ) :=
  ((-(Δ:ℂ)/2) • (1:Product.Physical R)) + Impurity.reference Δ R

theorem reference_value (Δ : ℝ) (R : ℕ) :
    gen Δ (R+1) =
    (((Δ:ℂ)/2+ R*Δ) • (1:Product.Physical (R+1))) -
    (-2:ℝ) • (∑ i ∈ range R, interactionEnergy Δ 0 (R+1) i (i+1)) := by
  have ht := Gibbs.Bond.exponent_eq 1 0 0 0 1 0 Δ 0 false one_ne_zero (R+1)
  simp only [div_one,free_ends,neg_smul,one_smul,zero_smul,add_zero,dimensionless,
    hamiltonian,endEnergy,sub_zero,Bool.false_eq_true,ite_false,neg_zero,ite_self,
    Nat.add_sub_cancel] at ht
  rw [gen,Impurity.reference,ht,←add_assoc,←add_smul]
  have he : (-(Δ:ℂ)/2) + ((R+1:ℕ):ℂ)*Δ = (Δ:ℂ)/2 + R*Δ := by push_cast;ring
  rw [he,sub_eq_add_neg,neg_smul]

theorem linear (hW : Physical W) (hw : W.s W.η ≠ 0) {Δ : ℝ} (hΔ : W.c W.η = Δ)
    (x y : Spins (R+1)) :
    2*W.s W.η * Matrix.trace
        (dot (fun a => line W a x y (List.finRange (R+1)).reverse) * cap W) =
      gen Δ (R+1) x y := by
  let l := ((List.finRange R).map Fin.castSucc).reverse
  have he : (List.finRange (R+1)).reverse = Fin.last R :: l := by
    simp [List.finRange_succ_last,l]
  have hn := path_insertions hW hw x y [] (Fin.last R) l
    (by simp [←he,List.nodup_finRange]) (fun j => by simp [←he])
  rw [show same x y [] = 1 by rfl,one_mul] at hn
  have hp := Cumulant.finite_path Δ x y (Nat.lt_succ_self R)
  rw [he,step hW hw,←he,same_all,hn,hΔ]
  rw [walk_split _ (edgeH Δ x y) ((Δ:ℂ) * delta x y) (fun i j => by
    rw [entry_split W hw,hΔ])]
  rw [reference_value,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  change _ + (_ - walk (edgeH Δ x y) ⟨R,_⟩
    ((List.finRange R).map (Fin.castLE (Nat.lt_succ_self R).le)).reverse) = _
  rw [hp,Matrix.one_apply]
  simp only [l,List.length_reverse,List.length_map,List.length_finRange,delta]
  ring

theorem first (hW : Physical W) (hw : W.s W.η ≠ 0) {Δ : ℝ} (hΔ : W.c W.η = Δ)
    (hr : 0 < R) : FirstOrder (row W R) (gen Δ R) := by
  have he (x y : Spins R) : AnalyticAt ℂ
      (fun a => Matrix.trace (line W a x y (List.finRange R).reverse * cap W)) 0 :=
    ((line_entire W x y _).mul (D:=fun _ => cap W) (fun _ _ => analyticAt_const)).trace
  refine ⟨fun x y => entire_shift W (he x y),?_,?_⟩
  · ext x y
    change Matrix.trace (line W (displacement W 0) x y (List.finRange R).reverse * cap W) = _
    rw [shift_zero,cap_at_zero hW hw,same_all,Matrix.one_apply]
    rfl
  · intro x y
    have hh := step_shift W (he x y)
    have hd : dot (fun _ => cap W) = 0 := by ext; simp [dot]
    have eq := (regular_line W x y (List.finRange R).reverse).mark_mul
      (regular_constant (cap W))
    rw [hd,mul_zero,Matrix.trace_zero,add_zero] at eq
    unfold mark at eq
    rw [eq] at hh
    cases R with
    | zero => omega
    | succ R =>
      rw [linear hW hw hΔ] at hh
      exact hh

#print axioms first
#print axioms reference_value
#print axioms linear
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cut
end
