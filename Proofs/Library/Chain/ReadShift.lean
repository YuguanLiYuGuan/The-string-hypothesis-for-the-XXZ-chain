import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Moving a row, versus matching two rows, in the introduction. -/
noncomputable section
namespace XXZ.Reading.Rows
open Filter MeasureTheory
open scoped Topology

theorem translated (μ : ProbabilityMeasure ℂ) (v : ℂ) :
    (μ.prod (diracProba v)).map (fun p : ℂ × ℂ => p.1 + p.2) =
      μ.map (fun z => z + v) := by
  apply Subtype.ext
  change (((μ : Measure ℂ).prod (Measure.dirac v)).map (fun p => p.1 + p.2)) = _
  rw [Measure.prod_dirac, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem weak_shift {μ : ℕ → ProbabilityMeasure ℂ} {ν : ProbabilityMeasure ℂ}
    {v : ℕ → ℂ} (hm : Tendsto μ atTop (𝓝 ν)) (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun L => (μ L).map (fun z => z + v L)) atTop (𝓝 ν) := by
  have hd := (continuous_diracProba.tendsto _).comp hv
  have hp := (ProbabilityMeasure.continuous_prod.tendsto _).comp (hm.prodMk_nhds hd)
  have ha := (ProbabilityMeasure.continuous_map
    (f := fun p : ℂ × ℂ => p.1+p.2) (by fun_prop)).tendsto (ν.prod (diracProba 0))
  have hz : ν.map (fun z => z + (0 : ℂ)) = ν := by
    apply Subtype.ext
    simp
  have ht := ha.comp hp
  simp only [Function.comp_def, translated, hz] at ht
  exact ht

theorem scaled_shift {μ : ℕ → ProbabilityMeasure ℂ} {ν : ProbabilityMeasure ℂ}
    (hm : Tendsto μ atTop (𝓝 ν)) (c : ℂ) :
    Tendsto (fun L => (μ L).map (fun z => z+c/L)) atTop (𝓝 ν) := by
  apply weak_shift hm
  simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
    ((tendsto_inv₀_cobounded.comp (tendsto_natCast_atTop_cobounded (α := ℂ))).const_mul c)

theorem half_spacing (L i j : ℕ) (hL : 0 < L) :
    1/(2*(L:ℝ)) ≤ |(i:ℝ)/L + 1/(2*(L:ℝ)) - (j:ℝ)/L| := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  rcases le_or_gt j i with h|h
  · have e : (j:ℝ)/L ≤ (i:ℝ)/L := div_le_div_of_nonneg_right (by exact_mod_cast h) hl.le
    exact le_trans (by linarith) (le_abs_self _)
  · have e : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast h
    refine le_trans ?_ (neg_le_abs _)
    field_simp
    linarith

theorem obstruction (L i j : ℕ) (hL : 0 < L) (x : ℝ) :
    1/(4*(L:ℝ)) ≤ max |(i:ℝ)/L + 1/(2*(L:ℝ))-x| |(j:ℝ)/L-x| := by
  let a := (i:ℝ)/L + 1/(2*(L:ℝ))
  let b := (j:ℝ)/L
  have h : 1/(2*(L:ℝ)) ≤ |a-b| := half_spacing L i j hL
  have e : |a-b| ≤ |a-x|+|b-x| := by
    simpa only [Real.dist_eq] using dist_triangle_right a b x
  have w : 2*(1/(4*(L:ℝ))) = 1/(2*(L:ℝ)) := by ring
  change _ ≤ max |a-x| |b-x|
  linarith [le_max_left |a-x| |b-x|, le_max_right |a-x| |b-x|]

theorem midpoint (a b : ℝ) :
    max |a-(a+b)/2| |b-(a+b)/2| = |a-b|/2 := by
  rw [show a-(a+b)/2 = (a-b)/2 by ring,
      show b-(a+b)/2 = -((a-b)/2) by ring, abs_neg, max_self, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]

#print axioms scaled_shift
#print axioms obstruction
#print axioms midpoint
end XXZ.Reading.Rows
end
