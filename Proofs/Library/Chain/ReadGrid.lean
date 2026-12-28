import ReadShift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
namespace XXZ.Reading.Rows
open MeasureTheory Filter Set Finset
open scoped Topology

theorem optimal (a b x : ℝ) :
    max |a-(a+b)/2| |b-(a+b)/2| ≤ max |a-x| |b-x| := by
  rw [midpoint]
  have h : |a-b| ≤ |a-x| + |b-x| := by
    simpa only [Real.dist_eq] using dist_triangle_right a b x
  linarith [le_max_left |a-x| |b-x|, le_max_right |a-x| |b-x|]

theorem complex_obstruction (L i j : ℕ) (hL : 0 < L) (x a : ℝ) :
    1/(4*(L:ℝ)) ≤ max ‖(i:ℂ)/L + 1/(2*(L:ℂ)) + a*Complex.I - (x+a*Complex.I)‖
      ‖(j:ℂ)/L - a*Complex.I - (x-a*Complex.I)‖ := by
  have eq (r s : ℝ) (u : ℂ) : ‖(r:ℂ)+u-((s:ℂ)+u)‖ = |r-s| := by
    rw [add_sub_add_right_eq_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have ht := eq ((i:ℝ)/L + 1/(2*(L:ℝ))) x (a * Complex.I)
  have hb := eq ((j:ℝ)/L) x (-(a * Complex.I))
  push_cast at ht hb
  rw [ht, sub_eq_add_neg ((j:ℂ)/L), sub_eq_add_neg (x:ℂ), hb]
  exact obstruction L i j hL x

theorem row_translations {μ : ℕ → ProbabilityMeasure ℂ} {ν : ProbabilityMeasure ℂ}
    (h : Tendsto μ atTop (𝓝 ν)) :
    Tendsto (fun L => (μ L).map (fun z => z+Complex.I/L)) atTop (𝓝 ν) ∧
    Tendsto (fun L => (μ L).map (fun z => z-Complex.I/L)) atTop (𝓝 ν) ∧
    Tendsto (fun L => (μ L).map (fun z => z+1/(2*(L:ℂ)))) atTop (𝓝 ν) := by
  refine ⟨scaled_shift h _, ?_, ?_⟩
  · simpa only [neg_div, sub_eq_add_neg] using scaled_shift h (-Complex.I)
  · simpa only [div_div] using scaled_shift h (1/2)

/-- Right endpoints (c = 0) and the half-step offset (c = 1/2) have
the same limit against every continuous real test. -/
theorem row_limit {f : ℝ → ℝ} (hf : Continuous f) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    Tendsto (fun L : ℕ => (∑ i ∈ range L, f (((i:ℝ)+1)/L+c/L)) / L)
      atTop (𝓝 (∫ x in (0:ℝ)..1, f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hd,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (s := Icc (0:ℝ) 2) hf.continuousOn) (ε/2) (by linarith)
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).eventually (gt_mem_nhds hd)] with L hL hδ
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hp : (0:ℝ) < L := by linarith
  let a (i : ℕ) := (i:ℝ)/L
  have r : ∑ i ∈ range L, (∫ x in a i..a (i+1), f x) = ∫ x in (0:ℝ)..1, f x := by
    have hh := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := L)
      (fun i _ => hf.intervalIntegrable (μ := volume) (a i) (a (i+1)))
    simpa only [a, Nat.cast_zero, zero_div, div_self hp.ne'] using hh
  rw [dist_eq_norm, ← r, Finset.sum_div, ← sum_sub_distrib]
  refine lt_of_le_of_lt (norm_sum_le _ _) ?_
  apply lt_of_le_of_lt (b := ∑ _i ∈ range L, ε/2 * (1/(L:ℝ)))
  · apply sum_le_sum
    intro i hi
    have hx : (i:ℝ)+1 ≤ L := by exact_mod_cast (mem_range.mp hi)
    have hpos : 0 ≤ a i := div_nonneg (by positivity) hp.le
    have e : a (i+1) - a i = 1/(L:ℝ) := by simp only [a,Nat.cast_add,Nat.cast_one]; ring
    have hle : a i ≤ a (i+1) := by linarith [one_div_nonneg.mpr hp.le]
    have ht : a (i+1) ≤ 1 := by simpa [a,div_le_iff₀ hp] using hx
    let y := a (i+1)+c/L
    have ht' : 0 ≤ c/L := div_nonneg hc.1 hp.le
    have hc' : c/L ≤ 1/(L:ℝ) := div_le_div_of_nonneg_right hc.2 hp.le
    have hu : 1/(L:ℝ) ≤ 1 := (div_le_iff₀ hp).2 (by simpa using hl)
    have key : ‖∫ x in a i..a (i+1), f y - f x‖ ≤ ε/2 * |a (i+1) - a i| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hxx
      rw [uIoc_of_le hle] at hxx
      rw [← dist_eq_norm]
      obtain ⟨hx1,hx2⟩ := hxx
      apply le_of_lt
      apply h (x := y) (y := x)
      · constructor <;> dsimp only [y] <;> linarith
      · constructor <;> linarith
      · rw [Real.dist_eq, abs_lt]
        change 2/(L:ℝ) < δ at hδ
        rw [show 2/(L:ℝ) = 1/L + 1/L by ring] at hδ
        dsimp only [y]
        constructor <;> linarith
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul,e,abs_of_pos (one_div_pos.mpr hp),
        one_div, inv_mul_eq_div] at key
    simpa only [y, a, Nat.cast_add, Nat.cast_one, one_div] using key
  · rw [sum_const, card_range,nsmul_eq_mul,show (L:ℝ)*(ε/2*(1/(L:ℝ)))=ε/2 by field_simp]
    linarith

theorem row_weak {F : ℂ → ℝ} (hf : Continuous F) (a : ℝ) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    Tendsto (fun L : ℕ => (∑ i ∈ range L, F ((((i:ℝ)+1)/L+c/L : ℝ) + a*Complex.I)) / L)
      atTop (𝓝 (∫ x in (0:ℝ)..1, F (x+a*Complex.I))) :=
  row_limit (f := fun x => F (x+a*Complex.I)) (by fun_prop) hc

#print axioms row_weak
#print axioms optimal
#print axioms complex_obstruction
#print axioms row_translations
#print axioms row_limit
end XXZ.Reading.Rows
end
