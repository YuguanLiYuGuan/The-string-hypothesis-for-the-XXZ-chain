import StringsIX.SpinImpField
import StringsIX.SpinImpFirst

/-! Reverse the finite traces in §6.3, including the normalization
of the inserted column. This proves the finite part of the series
comparison at every positive chain length. -/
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
variable {I : Type} [Fintype I] [DecidableEq I] {y : ℂ}

theorem gibbs_diag (q : I → ℝ) :
    NormedSpace.exp (diag q) = Matrix.diagonal (gibbs q) := by
  rw [diag,Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp,gibbs,Complex.exp_eq_exp_ℂ]

theorem physical_partition (J : Square I ℂ) (q : I → ℝ) (h : Commute J (diag q)) (t : ℝ) :
    Chain.partition J q t = partitionC J (gibbs q) t := by
  change Matrix.trace (NormedSpace.exp ((t:ℂ) • J + diag q)) = _
  rw [Matrix.exp_add_of_commute _ _ (h.smul_left _),gibbs_diag,Matrix.trace_mul_comm]
  rfl

theorem partition_zero [Nonempty I] (J : Square I ℂ) (q : I → ℝ) :
    partitionC J (gibbs q) 0 ≠ 0 := by
  rw [partitionC,at_time_zero,mul_one,←gibbs_diag]
  exact Partition.nonzero q

theorem jet_const (S : Finset (Fin n)) (c : ℂ) :
    Jets.mixed direction S (fun _ => c) = fun _ => if S=∅ then c else 0 := by
  induction S using Finset.induction_on_min with
  | empty => simp [Jets.empty]
  | insert i S hi ih =>
    rw [Jets.insert_min direction hi,ih]
    funext x
    simp [Jets.partialAt]

theorem jet_scale {F : Variables n → ℂ} (hF : AnalyticAt ℂ F 0) (c : ℂ)
    (S : Finset (Fin n)) :
    Jets.mixed direction S (fun b => c * F b) 0 = c * Jets.mixed direction S F 0 := by
  change Jets.mixed direction S ((fun _ => c) * F) 0 = _
  rw [Jets.mul _ analyticAt_const hF]
  simp [jet_const,ite_mul]

theorem compare_finite {I' : Type} [Fintype I'] [DecidableEq I'] [Nonempty I']
    {P : ℂ → Square I ℂ} {J : Square I ℂ} {D : ℂ → Square I' ℂ} {H : Square I' ℂ}
    (hp : FirstOrder P J) (hd : FirstOrder D H)
    (q : I → ℝ) (q' : I' → ℝ) (hc : Commute J (diag q)) (hc' : Commute H (diag q'))
    (S : Finset (Fin n)) :
    iteratedDeriv S.card (fun t => Chain.partition J q t / Chain.partition H q' t) 0 =
      Jets.mixed direction S (fun b => rows (gibbs q) P b / rows (gibbs q') D b) 0 := by
  have hv := hd.same (gibbs q') n
  have hn : rows (gibbs q') D (0:Variables n) ≠ 0 := by
    have he := hv.equal ∅
    rw [Jets.empty,Jets.empty] at he
    simp only [Pi.zero_apply,sum_const_zero] at he
    simp only [rows,Pi.zero_apply,he]
    exact partition_zero _ _
  have hs := (hp.same (gibbs q) n).ratio hv hn
  simp only [physical_partition _ _ hc,physical_partition _ _ hc']
  exact jets_to_real ((partition_analytic J (gibbs q)).div (partition_analytic H (gibbs q'))
    (partition_zero _ _)) hs S

theorem reverse (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ)
    (hy : Good W (m+1) y) (hR : 0 < R) (S : Finset (Fin n)) :
    iteratedDeriv S.card (Chain.ratio (model W) z R (m+1) y) 0 =
      Jets.mixed direction S (relative W z m y R) 0 / (gFactor W (m+1) y)^n := by
  have hp := extra_first hW hw hR hy
  have hd := ordinary_first hW hw hR
  have he := compare_finite hp hd (jointField R m z) (field R z)
    (commute_extra W z R m y) (commute_basic W z R) S
  rw [←basic_weights,←extra_weights] at he
  let F := fun b : Variables n => extraPartition R W z m y b / basicPartition R W z b
  change iteratedDeriv S.card (Chain.ratio (model W) z R (m+1) y) 0 =
    Jets.mixed direction S F 0 at he
  have hn : basicPartition R W z (0:Variables n) ≠ 0 := by
    have e := (hd.same (gibbs (field R z)) n).equal ∅
    rw [Jets.empty,Jets.empty] at e
    simp only [Pi.zero_apply,sum_const_zero] at e
    simp only [basicPartition,basic_weights,rows,Pi.zero_apply,e]
    exact partition_zero _ _
  have hf : AnalyticAt ℂ F 0 :=
    (hp.same (allWeights R (columnWeight z m) (spinWeight z)) n).left.div
      (hd.same (ordinaryWeights R (spinWeight z)) n).left hn
  have hg : (gFactor W (m+1) y)^n ≠ 0 := pow_ne_zero _ (mul_ne_zero hy.1 hy.2)
  have e : relative W z m y R = fun b : Variables n => (gFactor W (m+1) y)^n * F b := by
    funext b
    unfold F
    rw [trace_ratio R W hw,mul_div_cancel₀ _ hg]
  rw [he,e,jet_scale hf,mul_div_cancel_left₀ _ hg]

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.gibbs_diag
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.physical_partition
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.partition_zero
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.jet_const
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.jet_scale
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.compare_finite
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.reverse
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
end
