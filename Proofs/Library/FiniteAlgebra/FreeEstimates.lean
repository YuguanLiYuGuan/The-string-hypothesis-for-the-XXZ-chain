import XXZ.PhaseThreeFreeSeparation

/-! Step 60, free point (1) and distribution §3. Use the explicit
table exponent 9 throughout (8)–(9), giving 5*9+7 in ProductAt.log_le.
The leading coefficient bound is used only for the normalized potential
and the geometric mean. -/
noncomputable section
open Filter Polynomial
open scoped Topology
namespace XXZ.Step60.Free
open Arithmetic Step22 Step33 Step37

theorem TestsAt.product {n : ℕ} (h : TestsAt n) : ProductAt n 9 := by
  obtain ⟨K,_,_,s,b,t,k,hk,hne,hprod⟩ := h
  have hnz : testGram s b t ≠ 0 := by
    intro h0
    exact hne (by rw [h0,coeff_zero])
  have he : (testGram s b t).natTrailingDegree = k := by
    refine le_antisymm (natTrailingDegree_le_of_ne_zero hne) ?_
    exact le_of_not_gt fun hlt => trailingCoeff_ne_zero.mpr hnz (hk _ hlt)
  apply productAt_of_test s b t hnz
  intro σ
  rw [trailingCoeff,he]
  exact hprod _

theorem TestsAt.log_bound {n : ℕ} (h : TestsAt n) (hn : 1 ≤ n) :
    0 ≤ Real.log (((xxzPoly n).eval 0 : ℤ) : ℝ) ∧
    Real.log (((xxzPoly n).eval 0 : ℤ) : ℝ) ≤
      52 * dimR n * lengthR n * Real.log (2 * lengthR n) := by
  refine ⟨Real.log_nonneg ?_,?_⟩
  · exact_mod_cast (show (1:ℤ) ≤ (xxzPoly n).eval 0 by have := eval_pos n 0; omega)
  simpa only [show 5*((9:ℕ):ℝ)+7 = 52 by norm_num] using h.product.log_le hn

theorem SpecializationAt.tests {n : ℕ} (h : SpecializationAt n) : TestsAt n := by
  obtain ⟨p,F,H,hm,hd⟩ := h
  exact H.tests hm hd

theorem specialization_log (h : ∀ᶠ n in atTop, SpecializationAt n) :
    ∀ᶠ n in atTop, 0 ≤ Real.log (((xxzPoly n).eval 0 : ℤ) : ℝ) ∧
      Real.log (((xxzPoly n).eval 0 : ℤ) : ℝ) ≤
        52 * dimR n * lengthR n * Real.log (2 * lengthR n) := by
  filter_upwards [h,eventually_ge_atTop 1] with n hn hpos
  exact hn.tests.log_bound hpos

theorem specialization_limits (h : ∀ᶠ n in atTop, SpecializationAt n) (hl : LeadingBound) :
    (∃ c : ℝ, ∀ᶠ n in atTop, |angleValue (xxzPoly n) 2| ≤
      c * (Real.log (2 * lengthR n) / lengthR n)) ∧
    Tendsto (fun n => angleValue (xxzPoly n) 2) atTop (𝓝 0) ∧
    Tendsto geometricMean atTop (𝓝 (1/2)) := by
  have ht := specialization_testProducts h
  exact ⟨abs_angle_two_le ht.productBound hl,ht.angle_two hl,ht.geometricMean_tendsto hl⟩

end XXZ.Step60.Free
