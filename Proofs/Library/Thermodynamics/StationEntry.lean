import XXZ.PhaseFourStationJet
import XXZ.PhaseFourDetOrbitDiff
import XXZ.PhaseFourJLog

/-! The derivatives in the uneliminated system are bounded by Cauchy's
inequality in the coefficient coordinates, with an exponential cost. -/
noncomputable section
open Set Filter Real Matrix Metric
open scoped Topology
namespace XXZ.Step65.Station
open Step33 Step37 Step37.FcWronskian Det Orbits
variable {n : ℕ} {x : ℂ} {K : ℝ} {w : Index n → ℂ}

theorem entries (hx : ‖x‖ ≤ 2) (hk : 1 ≤ K) (hw : ∀ i, ‖w i‖ ≤ K) (i j) :
    ‖J (x/2) w i j‖ ≤ 384 * 256^n * K^2 := by
  have hf (p) : AnalyticAt ℂ (mapCoeff n (x/2)) p :=
    (equation_analytic n (x,p)).comp
      (show AnalyticAt ℂ (fun q : Index n → ℂ => (x,q)) p from
        analyticAt_const.prod analyticAt_id)
  have hc : ‖fderiv ℂ (mapCoeff n (x/2)) w‖ ≤ 384 * 256^n * K^2 := by
    refine derivative_bound (x:=w) (r:=2) hf (by positivity) ?_
      (mem_closedBall_self (by norm_num))
    intro u hu
    apply equation_bound hx hk hw (p:=(x,u))
    rw [mem_closedBall,Prod.dist_eq,max_le_iff]
    exact ⟨by simp, by simpa [mem_closedBall,show (2:ℝ)+1=3 by norm_num] using hu⟩
  let v := (Pi.single (finSumFinEquiv.symm j) 1 : Index n → ℂ)
  have hv : ‖v‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro k
    by_cases h : k = finSumFinEquiv.symm j <;> simp [v,h]
  have h := (norm_le_pi_norm (fderiv ℂ (mapCoeff n (x/2)) w v)
    (finSumFinEquiv.symm i)).trans ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hc hv (by positivity) (by positivity)))
  rw [fderiv_mapCoeff,mul_one] at h
  simpa [v,Matrix.mulVec_single,Det.J] using h

theorem max_cost {b : ℝ} (hn : 0 < n) :
    384 * 256^n * exp (b*n)^2 ≤ exp ((640+2*b)*n) := by
  have h : 384 ≤ exp ((384:ℝ)*n) := le_trans
    (by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]) (add_one_le_exp _)
  have h' : 256 ≤ exp (256:ℝ) := le_trans (by norm_num) (add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul h (pow_le_pow_left₀ (by norm_num) h' n)
    (by positivity) (by positivity)) (by positivity)).trans ?_
  rw [←exp_nat_mul,←exp_nat_mul,←exp_add,←exp_add]
  apply le_of_eq
  push_cast
  congr 1
  ring

end XXZ.Step65.Station
end
