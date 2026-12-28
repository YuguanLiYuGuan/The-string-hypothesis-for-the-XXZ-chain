import StringsIX.CumulIXLog

/-! At zero displacement the ordinary column has rank one.  Thus the
mixed logarithmic coefficients through order n are exact at every
length R > n.  The normalization of each of the n pairs is retained. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n R : ℕ}
open Matrix Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin
variable {W : Q.Weights}

def leading (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) (n : ℕ) (b : Variables n) :=
  (gFactor W 2 0)⁻¹ ^ n * (thermal hW hw z n).q 2 0 b

def spinSum (z : ℝ) := Real.exp (-z/2) * (1+Real.exp z)

theorem spinSum_pos (z : ℝ) : 0 < spinSum z := by unfold spinSum; positivity

theorem leading_zero (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) (n : ℕ) :
    leading hW hw z n 0 = spinSum z := by
  rw [leading,thermal_value,factor_two,inv_pow,mul_left_comm,
    inv_mul_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ hw))),mul_one]
  simp [spinSum,twist,Complex.ofReal_exp]

theorem leading_analytic (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) (n : ℕ) :
    AnalyticAt ℂ (leading hW hw z n) 0 :=
  analyticAt_const.mul ((thermal hW hw z n).regular 2 0)

theorem spin_same (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) (hR : n < R) :
    Same (basicPartition (n:=n) R W z) (fun b => leading hW hw z n b ^ R) := by
  let A := thermal hW hw z n
  let C := columnMatrix (n:=n) W z 1 0
  let M := fun b => Reduction.rest A.x (A.w b) (C b)
  let c := (gFactor W 2 0)⁻¹ ^ n
  have ha := thermal_spec hW hw z n
  have hr : M 0 = 0 := by
    unfold M A C
    rw [ha.1,ha.2.1,operator_rank]
  have hm (i j : Singlet.State n) : AnalyticAt ℂ (fun b => M b i j) 0 :=
    (analytic_operator W z 1 0 i j).sub
      ((A.analytic i).mul (analytic_operator W z 1 0 A.x j))
  have ht := Reduction.high_trace direction hm hr R (D:=fun _ => 1)
    (fun _ _ => analyticAt_const)
  let F := fun b => leading hW hw z n b ^ R
  let E := fun b => c^R * Matrix.trace (M b ^ R * 1)
  have hf : AnalyticAt ℂ F 0 := (leading_analytic hW hw z n).pow _
  have he : AnalyticAt ℂ E 0 := analyticAt_const.mul ht.1
  have hs : basicPartition (n:=n) R W z =ᶠ[𝓝 0] F + E := by
    filter_upwards [A.line,A.eigen hW hw] with b hb hb'
    have hv : C b *ᵥ A.w b = A.q 2 0 b • A.w b := by
      rw [show C b = columnMatrix W z 1 0 b from rfl,apply_operator]
      exact hb' 1 0
    have hsplit := Reduction.splitting hb.normalized hv (D:=1) (b:=1)
      (by simp) (show 0 < R by omega)
    rw [Matrix.mul_one,mul_one] at hsplit
    rw [basic_exchange]
    change c^R * Matrix.trace (C b ^ R) =
      (c * A.q 2 0 b)^R + c^R * Matrix.trace (M b ^ R * 1)
    rw [hsplit,mul_add,mul_pow]
    rfl
  refine ⟨(hf.add he).congr hs.symm,hf,fun S => ?_⟩
  rw [(Jets.congr direction hs S).self_of_nhds,Jets.add direction hf he]
  have hl : S.card < R := lt_of_le_of_lt (by simpa using card_le_univ S) hR
  unfold E
  rw [jet_scale ht.1,ht.2 S hl,mul_zero,add_zero]

theorem exact_log (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ)
    (hR : n < R) (S : Finset (Fin n)) :
    Jets.mixed direction S (fun b => log (basicPartition R W z b)) 0 =
      (R:ℂ) * Jets.mixed direction S (fun b => log (leading hW hw z n b)) 0 :=
  log_at_power (leading_analytic hW hw z n) (spinSum_pos z) (leading_zero hW hw z n)
    (spin_same hW hw z hR) S

theorem exact_axis (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ)
    (hR : n < R) (S : Finset (Fin n)) :
    iteratedDeriv S.card (fun t : ℝ =>
      log (partitionC (ordinaryJ W) (gibbs (field R z)) t)) 0 =
      (R:ℂ) * Jets.mixed direction S (fun b => log (leading hW hw z n b)) 0 := by
  have hp := ordinary_first hW hw (R:=R) (by omega)
  have hs := spin_same hW hw z hR
  have h0 := (value (hp.same (gibbs (field R z)) n)).symm
  simp only [Pi.zero_apply,sum_const_zero] at h0
  have hh := value hs
  rw [leading_zero,← Complex.ofReal_pow] at hh
  have hz : partitionC (ordinaryJ W) (gibbs (field R z)) 0 ∈ slitPlane := by
    rw [h0,←basic_weights]
    change basicPartition R W z (0:Variables n) ∈ slitPlane
    rw [hh]
    exact positive_slit (pow_pos (spinSum_pos z) _)
  rw [←log_rows hp _ hz,←basic_weights]
  exact exact_log hW hw z hR S

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.spinSum_pos
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.leading_zero
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.leading_analytic
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.spin_same
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.exact_log
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.exact_axis
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
end
