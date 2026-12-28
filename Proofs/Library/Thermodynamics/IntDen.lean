import XXZ.PhaseFourIntData
/-! The normalization cost has the same leading term as the endpoint factor.
This removes the one-sided scalar premise in the real asymptotic formula. -/
noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology ENNReal
namespace XXZ.Step65.Integral
open Arithmetic Step70 Step70.Angles Step70.Poles Step70.Relative Step37 Step33

theorem den_limit :
    Tendsto (fun n => Real.log ‖den n‖ / Near.W n) atTop (𝓝 (Real.log 4)) := by
  have hi : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hh := (hi.mul_const (2*Real.log 2)).add_const (Real.log 4)
  rw [zero_mul,zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hd : 0 < dimR n := Step22.states_pos _
  have h4 : ‖(4:ℂ)‖ = (4:ℝ) := by norm_num
  simp only [den,scale,norm_mul,norm_pow,Complex.norm_ofNat,Real.log_pow,
    Real.log_mul (by positivity : (2:ℝ)^(n+n) ≠ 0) (by positivity : (4:ℝ)^(n^2) ≠ 0),
    show (Fintype.card (Word n):ℝ) = dimR n from congrArg (Nat.cast : ℕ → ℝ) (sector_card (2*n) n),
    Near.W,Nat.cast_add,Nat.cast_pow]
  field_simp
  ring


end XXZ.Step65.Integral
end
