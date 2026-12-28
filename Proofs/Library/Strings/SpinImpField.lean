import StringsIX.SpinImpColumn
import StringsIX.SpinImpEnergy

/-! The chemical potentials are diagonal and commute with both
generators. The Boltzmann weights computed from these charges agree
with the diagonal weights in the finite trace exchange. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {n R d : ℕ}
open Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin
variable {W : Q.Weights} {m : ℕ}
variable {y : ℂ}

def tally (x : Spins R) (l : List (Fin R)) := (l.map fun i => (x i).toNat).sum

theorem tally_all (x : Spins R) : tally x (List.finRange R).reverse = count x := by
  simp only [tally,List.map_reverse,List.sum_reverse,count]
  induction R with
  | zero => simp
  | succ R ih =>
    rw [List.finRange_succ,List.map_cons,List.map_map,List.sum_cons,Fin.sum_univ_succ]
    rw [←ih (fun i => x i.succ)]
    rfl

theorem line_select (W : Q.Weights) (a : ℂ) (x u : Spins R) (l : List (Fin R))
    (b c : Pair) (h : tally x l + count b ≠ tally u l + count c) :
    line W a x u l b c = 0 := by
  induction l generalizing b with
  | nil =>
    have hb : b ≠ c := by rintro rfl;simp [tally] at h
    exact Matrix.one_apply_ne hb
  | cons i l ih =>
    rw [line_cons,Matrix.mul_apply]
    refine sum_eq_zero fun z _ => ?_
    by_cases he : tally x l + count z = tally u l + count c
    · have hb : (x i).toNat + count b ≠ (u i).toNat + count z := by
        change (x i).toNat + tally x l + count b ≠ (u i).toNat + tally u l + count c at h
        omega
      have hs : sectionK W a (x i) (u i) b z = 0 :=
        congrFun (selection W 1 0 _ _ _ _ hb) a
      rw [hs,zero_mul]
    rw [ih z he,mul_zero]

theorem ordinary_selection (W : Q.Weights) (x u : Spins R) (h : count x ≠ count u) :
    ordinaryJ W x u = 0 := by
  have e (a : ℂ) : Matrix.trace (line W a x u (List.finRange R).reverse) = 0 := by
    refine sum_eq_zero fun b _ => line_select W a x u _ b b ?_
    rw [tally_all,tally_all]
    omega
  simp [ordinaryJ,mark,e]

def field (R : ℕ) (z : ℝ) (x : Spins R) := z * Chain.charge x
def jointField (R m : ℕ) (z : ℝ) (x : Basis R (m+1)) :=
  z * (Chain.charge x.1 + (x.2.val-(((m+1:ℕ):ℝ)-1)/2))

def diag {I : Type} [DecidableEq I] (q : I → ℝ) :=
  Matrix.diagonal (fun x => (q x:ℂ))

def gibbs {I : Type} (q : I → ℝ) (x : I) := exp (q x:ℂ)

theorem charge_count (x : Spins R) : Chain.charge x = (count x:ℝ) - (R:ℝ)/2 := by
  rw [Chain.charge,count,Nat.cast_sum]
  congr 1
  exact sum_congr rfl fun i _ => by cases x i <;> simp

theorem commute_basic (W : Q.Weights) (z : ℝ) (R : ℕ) :
    Commute (ordinaryJ W) (diag (field R z)) := by
  show ordinaryJ W * diag (field R z) = diag (field R z) * ordinaryJ W
  ext x u
  rw [diag,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases h : count x=count u
  · simp only [field,charge_count,h,mul_comm]
  rw [ordinary_selection W x u h,zero_mul,mul_zero]

theorem commute_extra (W : Q.Weights) (z : ℝ) (R m : ℕ) (y : ℂ) :
    Commute (J W y) (diag (jointField R m z)) := by
  show J W y * diag (jointField R m z) = diag (jointField R m z) * J W y
  ext x u
  rw [diag,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases h : count x.1 + x.2.val = count u.1 + u.2.val
  · have hc : jointField R m z x = jointField R m z u := by
      have he := congrArg (fun k : ℕ => (k:ℝ)) h
      simp only [Nat.cast_add] at he
      rw [jointField,jointField,charge_count,charge_count]
      congr 1
      linear_combination he
    rw [hc,mul_comm]
  rw [J_preserves W y x u h,mul_zero,zero_mul]

theorem column_field (z : ℝ) (m : ℕ) (k : Fin (m+1)) :
    columnWeight z m k = exp ((z:ℂ) * (k.val-(m:ℂ)/2)) := by
  rw [columnWeight,twist,←Complex.exp_nat_mul,←Complex.exp_add]
  congr 1
  ring

theorem spin_field (z : ℝ) (b : Bool) :
    spinWeight z b = exp ((z:ℂ) * ((if b then 1 else 0) - 1/2)) := by
  rw [spinWeight,column_field]
  cases b <;> norm_num [finTwoEquiv]

theorem basic_weights (R : ℕ) (z : ℝ) :
    ordinaryWeights R (spinWeight z) = gibbs (field R z) := by
  funext x
  simp only [ordinaryWeights,spin_field,←Complex.exp_sum,←Finset.mul_sum,
    sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,gibbs,field,Chain.charge]
  push_cast
  simp only [apply_ite Complex.ofReal,Complex.ofReal_zero,Complex.ofReal_one]
  congr 1
  ring

theorem extra_weights (R m : ℕ) (z : ℝ) :
    allWeights R (columnWeight z m) (spinWeight z) = gibbs (jointField R m z) := by
  funext x
  change columnWeight z m x.2 * ordinaryWeights R (spinWeight z) x.1 = _
  rw [column_field,basic_weights,gibbs,field,gibbs,jointField,←Complex.exp_add]
  push_cast
  congr 1
  ring

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.tally_all
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.line_select
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.ordinary_selection
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.charge_count
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.commute_basic
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.commute_extra
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.column_field
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.spin_field
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.basic_weights
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.extra_weights
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
end
