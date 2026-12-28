import XXZ.PhaseThreeMain
import XXZ.PhaseThreeEndpoint
import XXZ.PhaseThreeInvert
import XXZ.PhaseThreeUpper

/-! Quadratic growth suffices for the logarithmic potential argument.
No sharp numerical upper constant is used here. -/
noncomputable section
open Filter
namespace XXZ.Step37
open Step22 Step33 Reduce

theorem degree_upper_all (n : ℕ) (hn : 2 ≤ n) :
    M n ≤ 2 * (2*n).choose n * (2*n)^2 := by
  have hη := show 0 < (1:ℝ) by norm_num
  obtain ⟨B,hi,he⟩ := exists_inversion (2*n) n hη
  have h : Matches n 1 B := he
  have hd := specialized_rank_of_physical hη (paired_physical n hη)
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_cosh] at hd
  rw [sq]
  exact M_le_short_general n _ (2*n) (2*n) hd (h.short hη (by omega) hi)

theorem degree_bounds_all (n : ℕ) (hn : 2 ≤ n) :
    (2*n).choose n * (2*n)^2 ≤ 32 * M n ∧
    M n ≤ 2 * (2*n).choose n * (2*n)^2 :=
  ⟨degree_thirty_two_all n hn, degree_upper_all n hn⟩

theorem degree_upper_eventually :
    ∀ᶠ n in atTop, (M n : ℝ) ≤ 2 * dimR n * lengthR n ^ 2 := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  unfold dimR lengthR
  exact_mod_cast degree_upper_all n hn

end XXZ.Step37
