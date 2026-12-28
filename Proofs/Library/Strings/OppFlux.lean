import StringsIX.OppResidue
import StringsIX.OppIXCutPass

/-! The scalar component of one insertion, indexed by its distance
from the right end. No tensor permutation is hidden in the length cast. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic Step61.Site.Fusion.Spin.MetricForm
open Matrix Finset Product Product.ScalarQuotient
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 670000

variable {M n : ℕ} {η u : ℂ}


abbrev Aux (M : ℕ) := DoubleIndex M M

def normal (M : ℕ) (η u : ℂ) (n : ℕ) := pass0 M η u (Product.order false n)

def derivPass (M : ℕ) (η u d : ℂ) (n : ℕ) :=
  Opp.error M n η u (Spin.scalar M η u) d (Product.order false n)

def columnD (M : ℕ) (η u d : ℂ) (n : ℕ) (i : Aux M) : Physical n :=
  ∑ j, unitLine M η j • derivPass M η u d n i j

def trWeight (hp : Interior M η) (i : Aux M) := dualLine hp (Pi.single i 1)

def traceD (hp : Interior M η) (u d : ℂ) (n : ℕ) : Physical n :=
  ∑ i, trWeight hp i • columnD M η u d n i

def response (hp : Interior M η) (u : ℂ) (k : ℕ) : Physical (k+1) :=
  transport (Nat.add_comm 1 k) (∑ i, Product.join false (columnD M η u 0 1 i)
    (leftScalar hp u (Product.order false k) i))

theorem normal_P (M : ℕ) (η u : ℂ) (n : ℕ) (i j : Aux M) :
    normal M η u n i j = P M n η u (Spin.scalar M η u) 0 false i j :=
  pass0_eq _ _ _ _ _ _

theorem normal_unit (hp : Interior M η) (hg : Spin.scalar M η u ≠ 0)
    (n : ℕ) (i : Aux M) :
    ∑ j, unitLine M η j • normal M η u n i j = unitLine M η i • (1:Physical n) :=
  pass_unit_eq hp hg _ i

theorem trWeight_sum (hp : Interior M η) :
    (∑ i, trWeight hp i * unitLine M η i) = 1 :=
  (dual_sum hp (unitLine M η)).symm.trans (dual_unit hp)

theorem derivPass_shift (M : ℕ) (η u d : ℂ) (n : ℕ) (i j : Aux M) :
    derivPass M η u d n i j =
      derivPass M η u 0 n i j - ((n:ℂ)*d) • normal M η u n i j := by
  rw [normal_P]
  simp only [derivPass,Opp.error,P,mul_zero,zero_smul,sub_zero]

theorem columnD_shift (hp : Interior M η) (hg : Spin.scalar M η u ≠ 0)
    (d : ℂ) (n : ℕ) (i : Aux M) :
    columnD M η u d n i =
      columnD M η u 0 n i - ((n:ℂ)*d) • unitLine M η i • (1:Physical n) := by
  unfold columnD
  rw [← normal_unit hp hg n i,Finset.smul_sum,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [derivPass_shift M η u d,smul_sub,smul_comm]

theorem traceD_shift (hp : Interior M η) (hg : Spin.scalar M η u ≠ 0)
    (d : ℂ) (n : ℕ) :
    traceD hp u d n = traceD hp u 0 n - ((n:ℂ)*d) • (1:Physical n) := by
  simp only [traceD,columnD_shift hp hg d,smul_sub,Finset.sum_sub_distrib]
  congr 1
  calc
    _ = ((n:ℂ)*d) • (∑ i, trWeight hp i • unitLine M η i • (1:Physical n)) := by
      rw [Finset.smul_sum]
      exact sum_congr rfl fun i _ => smul_comm _ _ _
    _ = _ := by simp only [smul_smul,← Finset.sum_smul,trWeight_sum,one_smul,mul_one]

#print axioms trWeight_sum
#print axioms derivPass_shift
#print axioms columnD_shift
#print axioms traceD_shift
end XXZ.StringsIX.Resonance.Opp
end
