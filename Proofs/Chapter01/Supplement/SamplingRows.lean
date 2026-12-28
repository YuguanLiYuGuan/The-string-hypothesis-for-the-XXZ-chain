import ReadGrid

/-! The half-spacing example in sections/01_introduction.tex, lines 88–96.
Use the existing row estimates with indices j+1 and k+1 for j,k : Fin L. -/
noncomputable section
namespace XXZ.Reading.Rows
open MeasureTheory Filter
open scoped Topology Real
set_option maxHeartbeats 650000

/-- Both horizontal samples on the upper row have the same limit. Taking
−a in the first statement also gives the unchanged lower row. -/
theorem upper_row_limits {F : ℂ → ℝ} (hf : Continuous F) (a : ℝ) :
    Tendsto (fun L : ℕ => (∑ j : Fin L, F ((((j.val:ℝ)+1)/L : ℝ) + a*Complex.I)) / L)
        atTop (𝓝 (∫ x in (0:ℝ)..1, F (x+a*Complex.I))) ∧
    Tendsto (fun L : ℕ =>
      (∑ j : Fin L, F ((((j.val:ℝ)+1)/L + 1/(2*(L:ℝ)) : ℝ) + a*Complex.I)) / L)
        atTop (𝓝 (∫ x in (0:ℝ)..1, F (x+a*Complex.I))) := by
  constructor
  · refine (row_weak hf a (c:=0) (by constructor <;> norm_num)).congr fun L => ?_
    rw [Finset.sum_range]
    simp
  · refine (row_weak hf a (c:=1/2) (by constructor <;> norm_num)).congr fun L => ?_
    rw [Finset.sum_range]
    simp only [div_div]

/-- Even allowing arbitrary imaginary coordinates in the target pair
cannot improve the lower bound forced by the real coordinates. -/
theorem rows_deviation {L : ℕ} (hL : 0 < L) (j k : Fin L) (a x b d : ℝ) :
    let upper := ((j.val:ℝ)+1)/L + 1/(2*(L:ℝ))
    let lower := ((k.val:ℝ)+1)/L
    1/(4*(L:ℝ)) ≤ max
      ‖((upper:ℂ)+a*Complex.I) - ((x:ℂ)+b*Complex.I)‖
      ‖((lower:ℂ)-a*Complex.I) - ((x:ℂ)+d*Complex.I)‖ := by
  intro upper lower
  have h : 1/(4*(L:ℝ)) ≤ max |upper-x| |lower-x| := by
    simpa [upper,lower] using obstruction L (j.val+1) (k.val+1) hL x
  exact h.trans (max_le_max
    (by simpa using Complex.abs_re_le_norm (((upper:ℂ)+a*Complex.I) - ((x:ℂ)+b*Complex.I)))
    (by simpa using Complex.abs_re_le_norm (((lower:ℂ)-a*Complex.I) - ((x:ℂ)+d*Complex.I))))

theorem rows_miss : ∀ᶠ L : ℕ in atTop, ∀ (j k : Fin L) (a x : ℝ),
    let upper := ((j.val:ℝ)+1)/L + 1/(2*(L:ℝ))
    let lower := ((k.val:ℝ)+1)/L
    Real.exp (-√L) < max
      ‖((upper:ℂ)+a*Complex.I) - ((x:ℂ)+a*Complex.I)‖
      ‖((lower:ℂ)-a*Complex.I) - ((x:ℂ)-a*Complex.I)‖ := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [h.eventually_lt_const (show (0:ℝ) < 1/4 by norm_num),
    eventually_gt_atTop 0] with L he hL
  intro j k a x upper lower
  have hpos : (0:ℝ) < L := Nat.cast_pos.mpr hL
  change √(L:ℝ)^2 * Real.exp (-√L) < 1/4 at he
  rw [Real.sq_sqrt hpos.le] at he
  have hδ : Real.exp (-√L) < 1/(4*(L:ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  exact hδ.trans_le (by simpa only [upper,lower,Complex.ofReal_neg,neg_mul,← sub_eq_add_neg]
    using rows_deviation hL j k a x a (-a))

#print axioms half_spacing
#print axioms obstruction
#print axioms complex_obstruction
#print axioms upper_row_limits
#print axioms rows_deviation
#print axioms rows_miss
end XXZ.Reading.Rows
end
