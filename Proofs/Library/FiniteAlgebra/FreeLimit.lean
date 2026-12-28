import XXZ.PhaseThreeFreeProduct

/-! Step 60, free point (1). The denominator in the normalized
resultant is the degree of the primitive integer polynomial in X.
No root-radius bound is used in this comparison. -/
noncomputable section
open Polynomial Finset Filter
open scoped Topology
namespace XXZ.Step60.Free
open Arithmetic Step22 Step33 Step37

theorem angle_two_eq (n : ℕ) :
    angleValue (xxzPoly n) 2 =
      (Real.log (((xxzPoly n).eval 0 : ℤ) : ℝ) - Real.log ((xxzPoly n).leadingCoeff : ℝ)) /
        (xxzPoly n).natDegree := by
  have hp : xxzPoly n ≠ 0 := leadingCoeff_ne_zero.mp (leading_pos n).ne'
  have hE : (polyC (xxzPoly n)).eval 0 = (((xxzPoly n).eval 0 : ℤ) : ℂ) := by
    simp [polyC,← coeff_zero_eq_eval_zero]
  have hL : (polyC (xxzPoly n)).leadingCoeff = ((xxzPoly n).leadingCoeff : ℂ) :=
    leadingCoeff_map_of_injective (show Function.Injective (Int.castRingHom ℂ)
      from Int.cast_injective) _
  have hn : (polyC (xxzPoly n)).eval 0 ≠ 0 := by
    simpa only [Complex.ofReal_zero,mul_zero] using eval_twice_ne_zero hp (xxzPoly_noReal n) 0
  have ha := leadingCoeff_ne_zero.mpr (polyC_ne_zero hp)
  have he : Ico 1 2 = ({1} : Finset ℕ) := by decide
  rw [angleValue_eq_sum hp (xxzPoly_noReal n) (by norm_num),he,sum_singleton,Nat.cast_one,
    one_mul,Nat.cast_ofNat,Real.cos_pi_div_two,potential,Complex.ofReal_zero,mul_zero,
    norm_div,Real.log_div (norm_ne_zero_iff.mpr hn) (norm_ne_zero_iff.mpr ha),hE,hL,
    Complex.norm_intCast,Complex.norm_intCast,Real.log_abs,Real.log_abs]

theorem abs_angle_two_le (h : ProductBound) (hl : LeadingBound) :
    ∃ c : ℝ, ∀ᶠ n in atTop, |angleValue (xxzPoly n) 2| ≤
      c * (Real.log (2 * lengthR n) / lengthR n) := by
  obtain ⟨a,ha⟩ := log_bound h
  obtain ⟨b,hb⟩ := hl
  refine ⟨32 * (a+b), ?_⟩
  filter_upwards [ha,hb,eventually_ge_atTop 2] with n hn hL hn'
  have hp : 1 ≤ ((xxzPoly n).leadingCoeff : ℝ) := by
    exact_mod_cast (show (1:ℤ) ≤ (xxzPoly n).leadingCoeff by have := leading_pos n; omega)
  have hD : 0 < dimR n := states_pos _
  have hlen : 0 < lengthR n := by unfold lengthR; positivity
  have hdeg : dimR n * lengthR n ^ 2 / 32 ≤ ((xxzPoly n).natDegree : ℝ) := by
    rw [xxzPoly_degree]
    exact degree_lower_real n hn' (coeffCommute_all _) (fullRank_all n)
  rw [angle_two_eq,abs_div,abs_of_nonneg (show 0 ≤ ((xxzPoly n).natDegree : ℝ) from Nat.cast_nonneg _)]
  refine (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hdeg).trans ?_
  refine (div_le_div_of_nonneg_right (abs_sub _ _) (by positivity)).trans ?_
  rw [abs_of_nonneg hn.1,abs_of_nonneg (Real.log_nonneg hp)]
  refine (div_le_div_of_nonneg_right (add_le_add hn.2 hL) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

theorem angle_two_tendsto (h : ProductBound) (hl : LeadingBound) :
    Tendsto (fun n => angleValue (xxzPoly n) 2) atTop (𝓝 0) := by
  obtain ⟨c,hc⟩ := abs_angle_two_le h hl
  have hL := length_tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  have hlim := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL).const_mul (2*c)
  rw [mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show Tendsto
    (fun n => -(2*c * (Real.log (2 * lengthR n) / (2 * lengthR n)))) atTop (𝓝 0) by
      simpa only [neg_zero,Function.comp_def,id] using hlim.neg) hlim
  · filter_upwards [hc] with n hn
    change -(2*c * (Real.log (2 * lengthR n) / (2 * lengthR n))) ≤ angleValue (xxzPoly n) 2
    rw [show 2*c * (Real.log (2 * lengthR n) / (2 * lengthR n)) =
      c * (Real.log (2 * lengthR n) / lengthR n) by ring]
    exact (abs_le.mp hn).1
  · filter_upwards [hc] with n hn
    change angleValue (xxzPoly n) 2 ≤ 2*c * (Real.log (2 * lengthR n) / (2 * lengthR n))
    rw [show 2*c * (Real.log (2 * lengthR n) / (2 * lengthR n)) =
      c * (Real.log (2 * lengthR n) / lengthR n) by ring]
    exact (abs_le.mp hn).2

end XXZ.Step60.Free
