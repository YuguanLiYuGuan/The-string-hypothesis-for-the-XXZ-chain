import XXZ.PhaseThreeParameterOrbit
import XXZ.PhaseThreeParameterAngles
import XXZ.PhaseThreeMain

/-! Step 61, (10). Uniformity includes unbounded denominators s.
The unconditional estimate uses the finite degree bound from step 14. -/
noncomputable section
open Matrix Polynomial Finset Filter
open scoped Topology
namespace XXZ.Step61.Fixed.Uniform
open Step22 Step33 Step34 Step36 Step37 Arithmetic
variable {n : ℕ}


open Real

theorem all_real_angle {s : ℕ} (hs : 0 < s) : AllReal (angleQ s) := by
  intro z hz
  rw [roots_angleQ hs] at hz
  obtain ⟨k,-,rfl⟩ := Multiset.mem_map.mp hz
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    Complex.re_ofNat,Complex.ofReal_mul,Complex.ofReal_ofNat]

theorem angle_scaled {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s : ℕ, 3 ≤ s →
      (2*(s/3:ℕ)*(2*γ)-(↑(s-1:ℕ):ℝ)*ε) * dimR n * n^2 ≤
        angleValue (xxzPoly n) s * (M n:ℝ) := by
  filter_upwards [all_real_sum hε,eventually_ge_atTop 2] with n h hn s hs
  have hs' : 0 < s := by omega
  have hq := h (angleQ s) (angleQ_monic hs') (all_real_angle hs')
  have hP := xxzPoly_pos hn
  rw [angle_identity hP.ne' (by intro hz; simp [hz] at hP) (xxzPoly_noReal n) hs',
    xxzPoly_degree,roots_angleQ hs',Multiset.map_map] at hq
  change (∑ k ∈ Ico 1 s, (gain (2*(cos (k*π/s):ℂ)).re - ε)*dimR n*n^2) ≤ _ at hq
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    Complex.re_ofNat,←sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ico,
    gain_sum hs'] at hq
  exact hq

theorem angle_min {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s : ℕ, 3 ≤ s →
      (γ-ε)*dimR n*n^2 ≤ angleValue (xxzPoly n) s / (↑(s-1:ℕ):ℝ) * (M n:ℝ) := by
  filter_upwards [angle_scaled hε] with n h s hs
  have hu : (0:ℝ) < (↑(s-1:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < s-1)
  have hd : (↑(s-1:ℕ):ℝ) ≤ 4*(s/3:ℕ) := by exact_mod_cast (by omega : s-1 ≤ 4*(s/3))
  rw [div_mul_eq_mul_div, le_div_iff₀ hu]
  refine le_trans ?_ (h s hs)
  rw [show (γ-ε)*dimR n*n^2*(↑(s-1:ℕ):ℝ) =
      (↑(s-1:ℕ):ℝ)*(γ-ε)*dimR n*n^2 by ring]
  have ha : 0 ≤ dimR n := by unfold dimR; positivity
  gcongr
  linarith only [mul_le_mul_of_nonneg_right hd γ_pos.le]

theorem degree_two {n : ℕ} (hn : 2 ≤ n) : (M n:ℝ) ≤ 2 * dimR n * n^2 := by
  have h : 2 * M n ≤ (2*n).choose n * (2*n*(2*n)) :=
    (degree_upper_half n hn).trans (by gcongr; omega)
  have hr : 2 * (M n:ℝ) ≤ dimR n * (2*(n:ℝ)*(2*n)) := by unfold dimR;exact_mod_cast h
  linarith

theorem uniform_lower {C b : ℝ} (hb : 0 < b) (h : b*C < γ)
    (hC : ∀ᶠ n in atTop, (M n:ℝ) ≤ C * dimR n * n^2) :
    ∀ᶠ n in atTop, ∀ s : ℕ, 3 ≤ s →
      b ≤ angleValue (xxzPoly n) s / (↑(s-1:ℕ):ℝ) := by
  filter_upwards [angle_min (sub_pos.mpr h),hC,eventually_ge_atTop 2] with n hn hm h2 s hs
  have hp := xxzPoly_pos h2
  rw [xxzPoly_degree] at hp
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < M n by exact_mod_cast hp)
  refine le_trans ?_ (hn s hs)
  linarith only [mul_le_mul_of_nonneg_left hm hb.le]

theorem all_denominators :
    ∀ᶠ n in atTop, ∀ s : ℕ, 3 ≤ s →
      0.000000000316 ≤ angleValue (xxzPoly n) s / (↑(s-1:ℕ):ℝ) :=
  uniform_lower (C := 2) (by norm_num) (by unfold γ η; linarith [arcosh_gt])
    ((eventually_ge_atTop 2).mono fun _ hn => degree_two hn)

theorem sharp_of_degree
    (hC : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (M n:ℝ) ≤ (C_M+ε) * dimR n * n^2) :
    ∀ᶠ n in atTop, ∀ s : ℕ, 3 ≤ s →
      0.00000000075 ≤ angleValue (xxzPoly n) s / (↑(s-1:ℕ):ℝ) := by
  have hh := (lt_div_iff₀ C_M_pos).mp ratio_gt
  let ε := (2*γ-0.0000000015*C_M)*100000000
  exact uniform_lower (by norm_num) (by unfold ε; linarith only [hh]) (hC ε (by unfold ε; linarith))


end XXZ.Step61.Fixed.Uniform

