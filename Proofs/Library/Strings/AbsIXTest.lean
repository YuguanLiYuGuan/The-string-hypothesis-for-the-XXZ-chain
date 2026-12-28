import StringsIX.AbsIXProject

/-! At a reduced rational angle the full period is a strict segment
throughout the closest-edge strip. This supplies the actual test in
the gap field of Extracted and fixes both signs of the shift. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Absolute
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 480000


open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Q.Generic
open Segment.Plane Prob Model MeasureTheory Selection Selection.Joint
open Resonance.Opp.General Resonance.Opp.Primitive
open scoped Classical
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "Cylinder" => Segment.Plane.Point
local notation "coord" => Segment.Plane.spectral
local notation "Root" => Selection.Point

variable {c : Model} {w : ℂ} {b z t : ℝ} {s p : ℕ}
  {ρ : FiniteMeasure (OnePoint ℂ)}

theorem sine_positive (h : p.Coprime s) (hp : (s:ℝ)*t = p*Real.pi)
    {k : ℕ} (hk : 0 < k) (hs : k < s) {y : ℝ} (hy : |y| < Real.pi/s) :
    0 < Real.sin (y+k*t) * Real.sin (k*t) := by
  let g (r : ℝ) := Real.sin (r+k*t) * Real.sin (k*t)
  have hδ := lt_of_le_of_lt (abs_nonneg _) hy
  have hz := Gauge.shifted_sine h hp hk hs (show |(0:ℝ)| < Real.pi/s by simpa)
  rw [zero_add] at hz
  have hg : 0 < g 0 := by simpa [g,pow_two] using sq_pos_of_ne_zero hz
  change 0 < g y
  by_contra! hn
  have hc : Continuous g := by unfold g; fun_prop
  obtain ⟨r,hr,he⟩ := intermediate_value_uIcc hc.continuousOn (mem_uIcc_of_le hn hg.le)
  have hh : |r| < Real.pi/s := by
    rw [abs_lt] at hy ⊢
    rcases mem_uIcc.mp hr with h|h <;> constructor <;> linarith
  exact mul_ne_zero (Gauge.shifted_sine h hp hk hs hh) hz he

theorem cos_terminal (h : p.Coprime s) (hp : (s:ℝ)*t = p*Real.pi)
    {k : ℕ} (hk : 0 < k) (hs : k < s) {y : ℝ} (hy : |y-Real.pi| < Real.pi/s) :
    Real.cos y < Real.cos (y+k*(2*t)) := by
  have hh := sine_positive h hp hk hs hy
  let u := y-Real.pi+k*t
  have h₁ : Real.cos y = -Real.cos (u-k*t) := by
    rw [← Real.cos_add_pi]
    congr 1; unfold u; ring
  have h₂ : Real.cos (y+k*(2*t)) = -Real.cos (u+k*t) := by
    rw [← Real.cos_add_pi]
    congr 1; unfold u; ring
  rw [h₁,h₂,Real.cos_sub u _,Real.cos_add u _]
  change 0 < Real.sin u * Real.sin (k*t) at hh
  linarith

theorem height_formula (w : ℂ) (t : ℝ) (k : ℕ) :
    H t (cylindrical w) k =
      Real.log (Real.sqrt ((Real.cosh w.re - Real.cos (w.im + k*(2*t)))/2)) := by
  unfold H cylindrical Segment.edgeHeight
  dsimp only
  rw [← AddCircle.coe_zsmul,← AddCircle.coe_add,Segment.cos_angle,zsmul_eq_mul,
    Int.cast_natCast]

theorem full_test (hs : 0 < s) (h : p.Coprime s) (hp : (s:ℝ)*t = p*Real.pi)
    (hw : w ∈ central s) : Segment.Plane.test t s (cylindrical w) := by
  refine ⟨hs,?_⟩
  intro k hk hk'
  have he : H t (cylindrical w) s = H t (cylindrical w) (↑(0:ℕ)) := by
    rw [height_formula,height_formula,show (s:ℝ)*(2*t) = p*(2*Real.pi) by
      linear_combination 2*hp,Real.cos_add_nat_mul_two_pi,Nat.cast_zero,zero_mul,add_zero]
  dsimp only
  rw [he]
  apply and_self_iff.mpr
  rw [height_formula,height_formula,Nat.cast_zero,zero_mul,add_zero]
  have hc := cos_terminal h hp hk hk' hw.2
  have h₀ := (Real.cos_le_one (w.im + k*(2*t))).trans_lt (Real.one_lt_cosh.mpr hw.1)
  have hh := half_pos (sub_pos.mpr h₀)
  exact Real.log_lt_log (Real.sqrt_pos.mpr hh)
    (Real.sqrt_lt_sqrt hh.le (div_lt_div_of_pos_right (sub_lt_sub_left hc _) zero_lt_two))

theorem first_position (w : ℂ) (t : ℝ) :
    exp (2*coord (cylindrical w) + Frames.displacement t 1) = exp (w+I*t) := by
  rw [exp_add,lift_exp,Frames.displacement,Nat.cast_one,show (2:ℂ)*1-1 = 1 by norm_num,
    one_mul,exp_add]

theorem last_position (w : ℂ) (hp : (s:ℝ)*t = p*Real.pi) :
    exp (2*coord (cylindrical w) + Frames.displacement t s) = exp (w-I*t) := by
  have he := congrArg Complex.ofReal hp
  rw [ofReal_mul,ofReal_natCast,ofReal_mul,ofReal_natCast] at he
  have hh : Frames.displacement t s = -(I*t) + p*(2*Real.pi*I) := by
    unfold Frames.displacement
    linear_combination 2*I*he
  rw [hh,exp_add,lift_exp,exp_add,exp_nat_mul_two_pi_mul_I,mul_one,sub_eq_add_neg w,exp_add]

theorem gap_eq (hp : (s:ℝ)*t = p*Real.pi) (ρ : FiniteMeasure (OnePoint ℂ)) (w : ℂ) :
    Family.gapAt ρ (Frames.displacement t) s (cylindrical w) =
      V ρ (w-I*t) - V ρ (w+I*t) := by
  rw [Family.gapAt,potential_shift ρ (first_position w t),potential_shift ρ (last_position w hp)]
  rfl

#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.sine_positive
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.cos_terminal
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.height_formula
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.full_test
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.first_position
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.last_position
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.gap_eq
end XXZ.StringsIX.Resonance.Opp.Absolute
end
