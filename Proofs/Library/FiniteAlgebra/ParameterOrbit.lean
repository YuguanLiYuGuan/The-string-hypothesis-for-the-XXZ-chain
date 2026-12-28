import XXZ.PhaseThreeParameterValue
import XXZ.PhaseThreeParameterRank
import XXZ.PhaseThreeConjugates

/-! Summed, degree-free form of (9) of step61_fixed. The choice of n
is uniform in the test polynomial. -/
noncomputable section
open Matrix Polynomial Finset Filter
open scoped Topology
namespace XXZ.Step61.Fixed.Uniform
open Step22 Step33 Step34 Step36 Step37 Arithmetic
variable {n : ℕ}

open Real

theorem at_all_real {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y : ℝ, ∃ F : ℤ[X], (polyC F).eval (y:ℂ) ≠ 0 ∧
      ∀ x : ℝ, (polyC F).eval (x:ℂ) ≠ 0 →
        (gain x - ε)*dimR n*n^2 + 2*log ‖(polyC F).eval (x:ℂ)‖ ≤ logRatio (xxzPoly n) x := by
  have hγ := γ_pos
  let δ := ε/(2*γ+2)
  have hd : 0 < δ := by unfold δ; positivity
  have heq : δ*(2*γ+2)=ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [basis_bound hd,choices hd,eventually_ge_atTop 2,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop ((2250000*γ+12)/δ))] with n ha hc hn ht y
  obtain ⟨a,hi,hb⟩ := ha
  obtain ⟨c,hg⟩ := hc a y
  obtain ⟨F,hF⟩ := from_coords hi c.f c.z
  refine ⟨F,by rw [←hF];exact_mod_cast c.ne,?_⟩
  intro x hx
  rw [←hF,Complex.norm_real,Real.norm_eq_abs]
  rw [←hF] at hx
  have hne : Minor a c.f c.z x ≠ 0 := by exact_mod_cast hx
  refine le_trans ?_ (c.estimate hn x hne)
  have hD : 0 ≤ dimR n := by unfold dimR; positivity
  have hs := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp ht)
    (mul_nonneg hD (Nat.cast_nonneg (α := ℝ) n))
  have h := mul_le_mul_of_nonneg_left hg (show (0:ℝ) ≤ 2*γ*n^2 by positivity)
  rw [←heq]
  linarith only [h,hb,hs]

theorem all_real_sum {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ Q : ℤ[X], Q.Monic → AllReal Q →
      ((polyC Q).roots.map (fun z => (gain z.re - ε)*dimR n*n^2)).sum ≤
        ((polyC Q).roots.map (logRatio (xxzPoly n))).sum := by
  filter_upwards [at_all_real hε] with n hn Q hm hr
  refine AllReal.sum_le _ _ ?_ Q hm hr
  simpa only [Complex.ofReal_re] using hn

end XXZ.Step61.Fixed.Uniform

