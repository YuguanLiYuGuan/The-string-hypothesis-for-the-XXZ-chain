import StringsIX.OppScalar
import AnnalsGibbs.NormScalarPass

/-! Full spin entries after the scalar projection. The factors
on both sides of the quotient entry are independent of the chain length. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic Step61.Site.Fusion.Spin.MetricForm
open Matrix Finset Product Product.ScalarQuotient
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 670000

variable {M n : ℕ} {η u : ℂ}


def leftScalar (hp : Interior M η) (u : ℂ) (σ : Equiv.Perm (Fin n))
    (j : DoubleIndex M M) : Physical n :=
  ∑ i, dualLine hp (Pi.single i 1) • pass0 M η u σ i j

def rem (hp : Interior M η) (u : ℂ) (σ : Equiv.Perm (Fin n))
    (i j : DoubleIndex M M) : Physical n :=
  pass0 M η u σ i j - unitLine M η i • leftScalar hp u σ j

def coeff (hp : Interior M η) (i j : DoubleIndex M M) (a b : Coord M) : ℂ :=
  fromPair hp (Pi.single j 1) b * embedding hp (Pi.single a 1) i

theorem leftScalar_apply (hp : Interior M η) (u : ℂ) (σ : Equiv.Perm (Fin n))
    (x y : Bits n) (j : DoubleIndex M M) :
    leftScalar hp u σ j x y = dualLine hp (fun i => pass0 M η u σ i j x y) := by
  rw [dual_sum]
  simp only [leftScalar,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

theorem rem_eq (hp : Interior M η) (u : ℂ) (σ : Equiv.Perm (Fin n))
    (i j : DoubleIndex M M) :
    Opp.rem hp u σ i j = ∑ a, ∑ b, coeff hp i j a b •
      ScalarQuotient.entry M η u σ a b := by
  ext x y
  let A := Matrix.of fun i j => pass0 M η u σ i j x y
  let v : Before M := Pi.single j 1
  let W := Matrix.of fun i j => ScalarQuotient.entry M η u σ i j x y
  have e : W *ᵥ fromPair hp v = fromPair hp (A *ᵥ v) :=
    pair_action (d:=bare M η u) hp rfl σ x y v
  have h : A *ᵥ v = fun i => pass0 M η u σ i j x y := by
    funext k
    simp [A,v,Matrix.mulVec,dotProduct,Pi.single_apply]
  have r : Opp.rem hp u σ i j x y = embedding hp (fromPair hp (A *ᵥ v)) i := by
    rw [embedding_eq,h,Opp.rem,Matrix.sub_apply,Matrix.smul_apply,leftScalar_apply,
      Pi.sub_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
  rw [r,← e,expand_coeff]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,
    Finset.sum_mul,W,Matrix.of_apply,coeff,v]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

theorem pass_unit_eq (hp : Interior M η) (hg : Spin.scalar M η u ≠ 0)
    (σ : Equiv.Perm (Fin n)) (i : DoubleIndex M M) :
    (∑ j, unitLine M η j • pass0 M η u σ i j) = unitLine M η i • (1:Physical n) := by
  ext x y
  have h := congrFun (unit_pass hp hg σ x y) i
  simp only [Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,Matrix.of_apply] at h
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [mul_comm (unitLine M η i),← h]
  exact sum_congr rfl fun j _ => mul_comm _ _

theorem leftScalar_unit (hp : Interior M η) (hg : Spin.scalar M η u ≠ 0)
    (σ : Equiv.Perm (Fin n)) :
    (∑ j, unitLine M η j • leftScalar hp u σ j) = 1 := by
  simp only [leftScalar,Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [smul_comm (unitLine M η _),← Finset.smul_sum,pass_unit_eq hp hg]
  simp only [smul_smul,← Finset.sum_smul,← dual_sum,dual_unit,one_smul]

#print axioms rem_eq
#print axioms pass_unit_eq
#print axioms leftScalar_unit
end XXZ.StringsIX.Resonance.Opp
end
