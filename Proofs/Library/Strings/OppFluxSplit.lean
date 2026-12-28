import StringsIX.OppFlux
import StringsIX.OppIXCutSplit

/-! Expand both passes at a cut, once on arbitrary columns and once on
the scalar line. This makes the bulk derivative a scalar response. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic Step61.Site.Fusion.Spin.MetricForm
open Matrix Finset Product Product.ScalarQuotient
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 670000

variable {M n : ℕ} {η u : ℂ}


variable {m : ℕ} {d : ℂ}

theorem derivPass_add (M : ℕ) (η u d : ℂ) (n m : ℕ) (i j : Aux M) :
    derivPass M η u d (n+m) i j =
      (∑ a, join false (derivPass M η u d n a j) (normal M η u m i a)) +
      (∑ a, join false (normal M η u n a j) (derivPass M η u d m i a)) := by
  simp only [normal_P,derivPass]
  exact error_split M n m η u _ d false i j

theorem normal_add (M : ℕ) (η u : ℂ) (n m : ℕ) (i j : Aux M) :
    normal M η u (n+m) i j =
      ∑ a, join false (normal M η u n a j) (normal M η u m i a) := by
  simp only [normal_P]
  exact Opp.split M n m η u _ 0 false i j

theorem columnD_add (hp : Interior M η) (hg : Spin.scalar M η u ≠ 0)
    (d : ℂ) (n m : ℕ) (i : Aux M) :
    columnD M η u d (n+m) i =
      (∑ j, join false (columnD M η u d n j) (normal M η u m i j)) +
      join false (1 : Physical n) (columnD M η u d m i) := by
  ext x y
  let a := Product.first false n m x
  let b := Product.first false n m y
  have h (j : Aux M) :
      (∑ t, unitLine M η t * normal M η u n j t a b) =
        unitLine M η j * (1 : Physical n) a b := by
    simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using
      congrArg (fun A : Physical n => A a b) (normal_unit hp hg n j)
  simp only [columnD,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    derivPass_add,Matrix.add_apply,Product.join,Matrix.of_apply,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
  apply congrArg₂ (· + ·)
  · rw [Finset.sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun t _ => (mul_assoc _ _ _).symm
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [← mul_assoc,← Finset.sum_mul]
  rw [h]
  ring

theorem traceD_add (hp : Interior M η) (hg : Spin.scalar M η u ≠ 0)
    (d : ℂ) (n m : ℕ) :
    traceD hp u d (n+m) =
      (∑ j, join false (columnD M η u d n j) (leftScalar hp u (Product.order false m) j)) +
      join false (1:Physical n) (traceD hp u d m) := by
  ext x y
  simp only [traceD,columnD_add hp hg,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.add_apply,Product.join,Matrix.of_apply,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum,leftScalar,trWeight,normal]
  apply congrArg₂ (· + ·)
  · rw [Finset.sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun t _ => mul_left_comm _ _ _
  exact sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem leftScalar_add (hp : Interior M η) (u : ℂ) (n m : ℕ) (j : Aux M) :
    leftScalar hp u (Product.order false (n+m)) j =
      ∑ a, join false (normal M η u n a j) (leftScalar hp u (Product.order false m) a) := by
  have h (k : ℕ) (j : Aux M) : leftScalar hp u (Product.order false k) j =
      ∑ i, trWeight hp i • normal M η u k i j := rfl
  ext x y
  simp only [h,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,normal_add,
    Product.join,Matrix.of_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun t _ => mul_left_comm _ _ _

#print axioms columnD_add
#print axioms traceD_add
#print axioms leftScalar_add
end XXZ.StringsIX.Resonance.Opp
end
