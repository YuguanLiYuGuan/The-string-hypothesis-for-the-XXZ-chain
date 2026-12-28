import StringsIX.NodeOperator
import StringsIX.CenterPower
import StringsIX.CenterDiagonal

/-! The height sums are finite and independent of L. The two ends are
estimated on the same compact set as the interior transfer coefficients. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Inversion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm.Line
open Complex Filter Matrix Finset Product XXZ.StringsIX.Returns Reorder.Fusion
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {c : Model} {n m : ℕ}

open Product.PassNorm
variable {b z Δ : ℝ}


variable {K : Type} [TopologicalSpace K] [CompactSpace K]
variable {W : K → ℂ}


private theorem sum_cap {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E]
    {A : ℝ} {X : ι → E} (h : ∀ i, ‖X i‖ ≤ A) :
    ‖∑ i, X i‖ ≤ (Fintype.card ι:ℝ)*A := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => A) fun i _ => h i).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]

theorem uniform_lower_trace (hW : Continuous W) (hw : ∀ y, (W y).re ≠ 0)
    (ha : ∀ y, (c.observe (W y) (hw y)).strip) :
    ∃ A : ℝ, ∀ y n, ‖(c.observe (W y) (hw y)).lowerTrace n 0‖ ≤ A := by
  obtain ⟨B,hB,hb⟩ := uniform_lower hW hw ha
  obtain ⟨D,hD,hd⟩ := uniform_edges (c:=c) hW hw
  let a : ℝ := Fintype.card c.Core
  refine ⟨max (a*(D*B)) (a*(a*(D*(B*B)))),fun y n => ?_⟩
  let u := c.observe (W y) (hw y)
  change ‖u.lowerTrace n 0‖ ≤ _
  rw [lowerTrace]
  split
  · refine le_max_of_le_left (sum_cap fun i => ?_)
    rw [norm_smul]
    exact mul_le_mul (hd y i i).1 (hb y n _ _ _) (norm_nonneg _) hD.le
  rename_i hp
  have hfalse : c.per = false := Bool.eq_false_iff.mpr hp
  refine le_max_of_le_right (sum_cap fun i => sum_cap fun j => ?_)
  rw [norm_smul]
  refine mul_le_mul ((hd y i j).2 hfalse) ?_ (norm_nonneg _) hD.le
  exact (norm_mul_le _ _).trans (mul_le_mul (hb y n _ _ _) (hb y n _ _ _)
    (norm_nonneg _) hB.le)

theorem element_lower (c : Model) (V : c.Basis) (i : c.Site) :
    ‖c.element V i (c.cutC 0)‖ ≤ ‖c.lowerTrace c.L 0‖ := by
  rw [cutC_lower_zero,map_smul,smul_eq_mul,norm_mul,c.unit_factor,one_mul]
  refine (c.estimate_full V i _).trans ?_
  exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [lift_unit,mul_one,Reorder.norm_op])

#print axioms uniform_lower_trace
#print axioms element_lower
end XXZ.StringsIX.Resonance.Model
end
