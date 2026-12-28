import StringsIX.SpinImpPositive
import StringsIX.SpinImpExpectation
import StringsIX.RatDifferentOne

/-! Spin zero at the additional site. Here the perturbation is a
scalar, so the finite ratio already equals the limiting answer for
every real b and every R≥2. -/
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

theorem zero_spin_block (W : Q.Weights) (y a : ℂ) (j k : Fin 1) :
    sectionB W y a j k = B₁ W y a • (1:Block) := by
  have hj := Subsingleton.elim j 0
  have hk := Subsingleton.elim k 0
  rw [hj,hk]
  ext x u
  by_cases e : x=u <;>
    simp [sectionB,B,ordered,localAction,slot,Pi.single_apply,e,
      Matrix.smul_apply,B₁,gFactor]

theorem zero_spin_transfer (W : Q.Weights) (y a : ℂ) (x u : Basis R 1) :
    transfer W y a x u = B₁ W y a * Matrix.trace
      (line W a x.1 u.1 (List.finRange R).reverse) := by
  rw [transfer_eq,zero_spin_block,Matrix.smul_mul,one_mul,Matrix.trace_smul,smul_eq_mul]

theorem scalar_analytic (W : Q.Weights) (y : ℂ) : AnalyticAt ℂ (B₁ W y) 0 := by
  have h := section_entire W y (0:Fin 1) 0 id id
  simp only [zero_spin_block,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one] at h
  exact h

theorem zero_spin_shift (hW : Physical W) (hw : W.s W.η ≠ 0) (hy : Good W 1 y)
    (hR : 0 < R) :
    J (R:=R) (d:=1) W y =
      extend (Fin 1) (ordinaryJ W) + site (phi W) W.η (W.s W.η) y • 1 := by
  have hn : (List.finRange R).reverse ≠ [] := by
    intro h
    have e := congrArg List.length h
    simp at e
    omega
  ext ⟨x,i⟩ ⟨u,k⟩
  have he := Subsingleton.elim k i
  subst k
  have hl := (regular_line W x u (List.finRange R).reverse).mark_has.differentiableAt.hasDerivAt
  have h := ((scalar_analytic W y).differentiableAt.hasDerivAt.fun_mul hl).deriv
  simp only [J,Matrix.of_apply,zero_spin_transfer,Matrix.add_apply,extend,Matrix.blockDiagonal_apply_eq,
    Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Prod.mk.injEq,and_true,ordinaryJ,mark]
  rw [h,line_trace hW hw x u _ hn,same_all,B₁_zero hy,←B₁_derivative hy,delta]
  ring

variable {I : Type} [Fintype I] [DecidableEq I]
theorem scalar_correction (K : Square I ℂ) (c t : ℂ) :
    correction K (extend (Fin 1) K + c • 1) t =
      exp (t*c) • (1:Square (I × Fin 1) ℂ) := by
  let A := extend (Fin 1) K
  have e : evolution (A + c • 1) t = exp (t*c) • evolution A t := by
    rw [evolution,evolution,smul_add,smul_smul,Matrix.exp_add_of_commute _ _
      ((Commute.one_right _).smul_right _),scalar_exp,Matrix.mul_smul,mul_one]
  have hi := time_inverse A (-t)
  rw [neg_neg] at hi
  change evolution A (-t) * evolution (A + c • 1) t = _
  rw [e,Matrix.mul_smul,hi]

omit [Fintype I] in
theorem scalar_trace (z : ℝ) (c : ℂ) :
    partialTrace (columnWeight z 0) (c • (1:Square (I × Fin 1) ℂ)) = c • (1:Square I ℂ) := by
  ext x u
  simp [partialTrace,columnWeight,twist,Matrix.one_apply]

theorem ratio_one (hW : Physical W) (hw : W.s W.η ≠ 0) (hy : Good W 1 y)
    (z : ℝ) (R : ℕ) (b : ℝ) :
    Chain.ratio (model W) z (R+2) 1 y b = exp (b * site (phi W) W.η (W.s W.η) y) := by
  have hn := denominator_ne hW hw R z b
  rw [physical_partition _ _ (commute_basic W z (R+2))] at hn
  rw [expectation W z (R+2) 0 y b,zero_spin_shift hW hw hy (by omega),scalar_correction,
    scalar_trace,basic_weights,periodic,Matrix.mul_smul,mul_one,Matrix.trace_smul,smul_eq_mul]
  exact mul_div_cancel_right₀ _ hn

theorem limit_one (hW : Physical W) (hw : W.s W.η ≠ 0) (hy : Good W 1 y) (z b : ℝ) :
    Tendsto (fun R => Chain.ratio (model W) z R 1 y b) atTop
      (𝓝 (exp (b * site (phi W) W.η (W.s W.η) y))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with R hR
  obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le' hR
  exact (ratio_one hW hw hy z L b).symm

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.zero_spin_block
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.zero_spin_shift
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.scalar_correction
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.ratio_one
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.limit_one
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
end
