import StringsIX.OppFluxSplit

/-! Projecting at the two ends gives the scalar derivative and errors
containing a single long quotient pass. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic Step61.Site.Fusion.Spin.MetricForm
open Matrix Finset Product Product.ScalarQuotient
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 670000

variable {M n : ℕ} {η u : ℂ}

variable {m : ℕ}

abbrev rowT (hp : Interior M η) (u : ℂ) (n : ℕ) :=
  leftScalar hp u (Product.order false n)
abbrev resid (hp : Interior M η) (u : ℂ) (n : ℕ) :=
  Opp.rem hp u (Product.order false n)

theorem cut_input (hp : Interior M η) (u d : ℂ) (m n : ℕ) (i j : Aux M) :
    derivPass M η u d (m+n) i j =
      (∑ a, join false (derivPass M η u d m a j) (normal M η u n i a)) +
      (∑ a, join false (resid hp u m a j) (derivPass M η u d n i a)) +
      join false (rowT hp u m j) (columnD M η u d n i) := by
  rw [derivPass_add,add_assoc]
  congr 1
  ext x y
  simp only [Matrix.sum_apply,join,Matrix.of_apply,Matrix.add_apply,
    resid,Opp.rem,normal,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    rowT,columnD,Finset.mul_sum,← Finset.sum_add_distrib]
  exact sum_congr rfl fun a _ => by ring

theorem cut_output (hp : Interior M η) (hg : Spin.scalar M η u ≠ 0)
    (d : ℂ) (n m : ℕ) (i : Aux M) :
    columnD M η u d (n+m) i =
      (∑ j, join false (columnD M η u d n j) (resid hp u m i j)) +
      join false (1:Physical n)
        (columnD M η u d m i - unitLine M η i • traceD hp u d m) +
      unitLine M η i • traceD hp u d (n+m) := by
  rw [columnD_add hp hg,traceD_add hp hg]
  ext x y
  simp only [Matrix.sum_apply,Matrix.add_apply,join,Matrix.of_apply,normal,
    resid,Opp.rem,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,mul_sub,
    Finset.sum_sub_distrib]
  have e {I : Type} [Fintype I] (a b : I → ℂ) (v : ℂ) :
      (∑ j, a j * (v * b j)) = v * ∑ j, a j * b j := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [e (fun j => columnD M η u d n j (Product.first false n m x)
    (Product.first false n m y)) (fun j => leftScalar hp u (Product.order false m) j
      (Product.last false n m x) (Product.last false n m y)) (unitLine M η i)]
  ring

theorem rowT_add (hp : Interior M η) (hg : Spin.scalar M η u ≠ 0)
    (n m : ℕ) (j : Aux M) :
    rowT hp u (n+m) j - join false (rowT hp u n j) (1:Physical m) =
      ∑ a, join false (resid hp u n a j) (rowT hp u m a) := by
  rw [rowT,leftScalar_add hp u n m j,← leftScalar_unit hp hg (Product.order false m)]
  ext x y
  simp only [join,Matrix.of_apply,Matrix.sub_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  simp only [normal,rowT,resid,Opp.rem,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

#print axioms cut_input
#print axioms cut_output
#print axioms rowT_add
end XXZ.StringsIX.Resonance.Opp
end
