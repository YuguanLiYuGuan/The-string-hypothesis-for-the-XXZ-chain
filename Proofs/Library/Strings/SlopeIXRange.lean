import StringsIX.SlopeIXTilt
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Trigonometric

/-! Interior slopes are attained as soon as p has the two linear
lower bounds. The matching upper bounds rule out both endpoints.
The physical partition estimate is an explicit separate assumption. -/
noncomputable section
namespace XXZ.StringsIX.SlopeIX
open Set Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 210000

variable {p : ℝ → ℝ} {z a b x y : ℝ}

variable {C D : ℝ}

theorem continuous (hp : ConvexOn ℝ univ p) : Continuous p :=
  continuousOn_univ.mp (hp.continuousOn isOpen_univ)

theorem minimizer_of_lower (hp : ConvexOn ℝ univ p)
    (hlo : ∀ x, |x|/2 - C ≤ p x) (ha : |a| < 1/2) :
    ∃ z, IsSubgradient p z a := by
  have hc : Continuous (fun x => p x - x*a) :=
    (continuous hp).sub (continuous_id.mul continuous_const)
  apply hc.exists_forall_le' 0
  have ht := tendsto_norm_cocompact_atTop (E:=ℝ)
  filter_upwards [ht.eventually_ge_atTop ((p 0 + C) / (1/2 - |a|))] with x hx
  rw [Real.norm_eq_abs,div_le_iff₀ (sub_pos.mpr ha)] at hx
  have he := (le_abs_self (x*a)).trans_eq (abs_mul x a)
  change p 0 - 0*a ≤ p x - x*a
  linarith only [hlo x,hx,he]

theorem subgradient_le (hhi : ∀ x, p x ≤ |x|/2 + D)
    (hz : IsSubgradient p z a) : a ≤ 1/2 := by
  by_contra! h
  obtain ⟨u,hu⟩ := exists_gt (max 0 ((D - p z + z*a)/(a-1/2)))
  obtain ⟨hu₁,hu₂⟩ := max_lt_iff.mp hu
  rw [div_lt_iff₀ (sub_pos.mpr h)] at hu₂
  have h' := hhi u
  rw [abs_of_pos hu₁] at h'
  linarith only [hu₂,h',hz u]

theorem subgradient_ge (hhi : ∀ x, p x ≤ |x|/2 + D)
    (hz : IsSubgradient p z a) : -(1/2) ≤ a := by
  by_contra! h
  have ha : 0 < -a-1/2 := by linarith only [h]
  obtain ⟨u,hu⟩ := exists_gt (max 0 ((D - p z + z*a)/(-a-1/2)))
  obtain ⟨hu₁,hu₂⟩ := max_lt_iff.mp hu
  rw [div_lt_iff₀ ha] at hu₂
  have h' := hhi (-u)
  rw [abs_neg,abs_of_pos hu₁] at h'
  linarith only [hu₂,h',hz (-u)]

theorem interior_slope (hp : ConvexOn ℝ univ p) (hs : StrictMidpoint p)
    (hhi : ∀ x, p x ≤ |x|/2 + D) (hz : IsSubgradient p z a) : |a| < 1/2 := by
  obtain ⟨x,hx⟩ := exists_lt z
  obtain ⟨y,hy⟩ := exists_gt z
  have h₁ := left_subgradient hp x
  have h₂ := right_subgradient hp y
  exact abs_lt.mpr ⟨(subgradient_ge hhi h₁).trans_lt (slope_lt hs h₁ hz hx),
    (slope_lt hs hz h₂ hy).trans_le (subgradient_le hhi h₂)⟩

theorem derivative_range (hp : ConvexOn ℝ univ p) (hu : UniqueSlope p) (hs : StrictMidpoint p)
    (hlo : ∀ x, |x|/2 - C ≤ p x) (hhi : ∀ x, p x ≤ |x|/2 + D) :
    range (deriv p) = Ioo (-(1/2)) (1/2) := by
  ext a
  constructor
  · rintro ⟨z,rfl⟩
    apply abs_lt.mp
    exact interior_slope hp hs hhi
      (subgradient_of_hasDerivAt hp ((differentiable hp hu) z).hasDerivAt)
  intro ha
  obtain ⟨z,hz⟩ := minimizer_of_lower hp hlo (abs_lt.mpr ha)
  exact ⟨z,(hasDerivAt_of_subgradient hp hu hz).deriv⟩

theorem log_cosh_bounds (x : ℝ) :
    |x|/2 ≤ Real.log (2*Real.cosh (x/2)) ∧
      Real.log (2*Real.cosh (x/2)) ≤ |x|/2 + Real.log 2 := by
  have he : 2*Real.cosh (x/2) = Real.exp (|x|/2) + Real.exp (-(|x|/2)) := by
    rw [← Real.cosh_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),Real.cosh_eq]
    ring
  let u := |x|/2
  have hpos : 0 < Real.exp u := Real.exp_pos _
  have hlo : Real.exp u ≤ 2*Real.cosh (x/2) := by
    rw [he]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  have hhi : 2*Real.cosh (x/2) ≤ Real.exp u * 2 := by
    rw [he,mul_two]
    exact add_le_add le_rfl
      (Real.exp_le_exp.mpr (neg_le_self (div_nonneg (abs_nonneg x) (by norm_num))))
  have h₁ := Real.log_le_log hpos hlo
  have h₂ := Real.log_le_log (hpos.trans_le hlo) hhi
  rw [Real.log_exp] at h₁
  rw [Real.log_mul hpos.ne' two_ne_zero,Real.log_exp] at h₂
  exact ⟨h₁,h₂⟩

theorem linear_bounds (h : ∀ x, |p x - Real.log (2*Real.cosh (x/2))| ≤ C) :
    (∀ x, |x|/2 - C ≤ p x) ∧ (∀ x, p x ≤ |x|/2 + (Real.log 2 + C)) := by
  constructor
  · intro x
    linarith only [(abs_le.mp (h x)).1,(log_cosh_bounds x).1]
  intro x
  linarith only [(abs_le.mp (h x)).2,(log_cosh_bounds x).2]

theorem pressure_range (hp : ConvexOn ℝ univ p) (hu : UniqueSlope p) (hs : StrictMidpoint p)
    (h : ∀ x, |p x - Real.log (2*Real.cosh (x/2))| ≤ C) :
    range (deriv p) = Ioo (-(1/2)) (1/2) :=
  derivative_range hp hu hs (linear_bounds h).1 (linear_bounds h).2

theorem minimizer_density (hp : ConvexOn ℝ univ p)
    (hlo : ∀ x, |x|/2 - C ≤ p x) {ν : ℝ} (hν : ν ∈ Ioo (0:ℝ) 1) :
    ∃ z, IsSubgradient p z (ν-1/2) := by
  apply minimizer_of_lower hp hlo
  exact abs_lt.mpr ⟨by linarith only [hν.1],by linarith only [hν.2]⟩

theorem pressure_tilt (hp : ConvexOn ℝ univ p) (hu : UniqueSlope p) (hs : StrictMidpoint p)
    (he : Function.Even p) (h : ∀ x, |p x - Real.log (2*Real.cosh (x/2))| ≤ C)
    {ν : ℝ} (hν : 0 < ν) (hν' : ν ≤ 1/2) :
    ∃! z, z ≤ 0 ∧ HasDerivAt p (ν-1/2) z :=
  unique_tilt hp hu hs he (sub_nonpos.mpr hν')
    (minimizer_density hp (linear_bounds h).1 ⟨hν,by linarith only [hν']⟩)

#print axioms XXZ.StringsIX.SlopeIX.continuous
#print axioms XXZ.StringsIX.SlopeIX.minimizer_of_lower
#print axioms XXZ.StringsIX.SlopeIX.subgradient_le
#print axioms XXZ.StringsIX.SlopeIX.subgradient_ge
#print axioms XXZ.StringsIX.SlopeIX.interior_slope
#print axioms XXZ.StringsIX.SlopeIX.derivative_range
#print axioms XXZ.StringsIX.SlopeIX.log_cosh_bounds
#print axioms XXZ.StringsIX.SlopeIX.linear_bounds
#print axioms XXZ.StringsIX.SlopeIX.pressure_range
#print axioms XXZ.StringsIX.SlopeIX.minimizer_density
#print axioms XXZ.StringsIX.SlopeIX.pressure_tilt
end XXZ.StringsIX.SlopeIX
end
