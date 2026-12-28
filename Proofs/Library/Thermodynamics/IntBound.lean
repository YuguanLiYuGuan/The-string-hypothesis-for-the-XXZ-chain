import XXZ.PhaseFourIntData
import XXZ.PhaseFourMovingJ
/-! A one-sided bound on the real additive constant. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Integral
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
variable {n : ℕ}
open Step60.Fusion Step61.Specialize Step70.Poles PhaseThreeCount Det
open Arithmetic Ray

open Step70

theorem cleared_lower
    (hp : AtPositive n)
    :
    ∃ b : ℝ, 0 < b ∧ 1 ≤ ‖den n‖*(b*‖(polyC (xxzPoly n)).leadingCoeff‖) ∧ ∀ a ∈ Set.Ioo (0:ℝ) 1, Irrational a →
      ‖Jvalue n a‖ * ‖(holes n).eval ((2*Step70.point a:ℝ):ℂ)‖ =
      b * (Near.value n (2*Step70.point a) * |(2*Step70.point a)^2-4|^(endpointPower n).toNat) := by
  obtain ⟨N,hN,b,hb,hl,he⟩ := calibrated_unit hp
  refine ⟨b,hb,hl,fun a hα hi => ?_⟩
  have ht := Jvalue_limit hN (pivots n hα hi)
  have ht' := (val_an (holes n) (atAngle a)).continuousAt.continuousWithinAt
    (s:={atAngle a}ᶜ)
  have hh := he _ (pure a) _ (ht.mul ht'.tendsto)
  rw [norm_mul,Ray.rhs,Pi.mul_apply,norm_mul,Ray.val,Ray.val,Ray.val,Ray.parameter,←Near.value_coe,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Near.value_pos n _),ends,eval_pow,eval_sub,
    eval_pow,eval_X,eval_ofNat,norm_pow,←ofReal_pow,←ofReal_ofNat,←ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at hh
  exact hh


def floorTerm (n : ℕ) : ℝ :=
  density n * (Step70.V n 0) + (endpointPower n:ℝ)/Near.W n * Real.log 4 -
    Real.log ‖den n‖ / Near.W n

theorem bound (hn : 2 ≤ n) (hp : AtPositive n) :
    ∃ b : ℝ, floorTerm n ≤ b ∧
      ∀ a ∈ Set.Ioo (0:ℝ) 1, Irrational a → normalized n a = Gfinite n a + b := by
  obtain ⟨c,hc,hc',he⟩ := cleared_lower hp
  refine ⟨(Real.log c + Real.log (Near.value n 0) + endpointPower n*Real.log 4)/Near.W n,?_,?_⟩
  · have hA : ‖(polyC (xxzPoly n)).leadingCoeff‖ ≠ 0 := by
      intro h0
      rw [h0,mul_zero,mul_zero] at hc'
      norm_num at hc'
    have hu := Real.log_nonneg hc'
    rw [Real.log_mul (norm_ne_zero_iff.mpr (den_ne n)) (mul_ne_zero hc.ne' hA),
      Real.log_mul hc.ne' hA] at hu
    have hw : 0 < Near.W n := by
      have h : 0 < n := by omega
      exact mul_pos (Step22.states_pos _) (by positivity)
    have hm : (M n:ℝ) ≠ 0 := by rw [←xxzPoly_degree]; exact_mod_cast (xxzPoly_pos hn).ne'
    rw [floorTerm,density,VN,mul_zero, div_mul_div_comm, mul_comm (Near.W n),mul_div_mul_left _ _ hm,
      div_mul_eq_mul_div,←add_div,←sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hw.le
  intro a hh hi
  have ht : |(2*point a)^2-4| ≠ 0 := by
    apply abs_ne_zero.mpr
    have hz := point_mem hh
    have e : (2*point a)^2-4 = (2*point a-2)*(2*point a+2) := by ring
    rw [e]
    exact mul_ne_zero (by linarith [hz.2]) (by linarith [hz.1])
  have hf := norm_ne_zero_iff.mpr (holes_unit (off_nodes n hh hi))
  have hv := Near.value_pos n (2*point a)
  have hs := he a hh hi
  have hJ : ‖Jvalue n a‖ ≠ 0 := left_ne_zero_of_mul (hs.symm ▸
    (mul_ne_zero hc.ne' (mul_ne_zero hv.ne' (pow_ne_zero (endpointPower n).toNat ht))))
  have hlog := congrArg Real.log hs
  rw [Real.log_mul hJ hf,log_holes (off_nodes n hh hi),Real.log_mul hc.ne'
    (mul_ne_zero hv.ne' (pow_ne_zero _ ht)),Real.log_mul hv.ne' (pow_ne_zero _ ht),Real.log_pow,
    ← Int.cast_natCast,Int.toNat_of_nonneg (end_nonneg n)] at hlog
  rw [normalized,Jnorm,Step70.Poles.loss,←add_div,hlog,endpointTerm,Gfinite,traceValue,
    Real.log_div hv.ne' (Near.value_pos _ _).ne']
  ring

end XXZ.Step65.Integral
end
