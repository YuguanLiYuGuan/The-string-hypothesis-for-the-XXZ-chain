import XXZ.FcBoxCount
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Analysis.SpecificLimits.Basic

/-! The change of filtration by a bounded shift does not affect the
leading coefficient of the binomial upper and lower bounds. -/

open Asymptotics Filter Finset
open scoped Topology
namespace XXZ.Step37.WeightedMap

theorem choose_shift_limit (d c : ℕ) :
    Tendsto (fun m : ℕ => ((m+d).choose d : ℝ) / ((m+d+c).choose d : ℝ))
      atTop (𝓝 1) := by
  have shift : (fun n : ℕ => (n : ℝ)) ~[atTop] (fun n => ((n+c : ℕ) : ℝ)) := by
    apply isEquivalent_of_tendsto_one
    simpa only [Pi.div_def, Nat.cast_add] using tendsto_natCast_div_add_atTop (c : ℝ)
  have h : (fun n : ℕ => (n.choose d : ℝ)) ~[atTop]
      (fun n => ((n+c).choose d : ℝ)) := by
    refine (isEquivalent_choose d).trans (IsEquivalent.trans ?_
      ((isEquivalent_choose d).comp_tendsto (tendsto_add_atTop_nat c)).symm)
    exact (shift.pow d).div (IsEquivalent.refl (u := fun _ : ℕ => (d.factorial : ℝ)))
  have hz : ∀ᶠ n : ℕ in atTop, ((n+c).choose d : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop d] with n hn
    exact_mod_cast Nat.choose_ne_zero_iff.mpr (show d ≤ n+c by omega)
  exact ((isEquivalent_iff_tendsto_one hz).mp h).comp (tendsto_add_atTop_nat d)

private theorem compare_choose (d c a b : ℕ)
    (h : ∀ m, a * (m+d).choose d ≤ b * (m+d+c).choose d) : a ≤ b := by
  have hl := (choose_shift_limit d c).const_mul (a : ℝ)
  rw [mul_one] at hl
  have hle : (a : ℝ) ≤ b := by
    refine le_of_tendsto hl (Eventually.of_forall fun m => ?_)
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show (0 : ℝ) < ((m+d+c).choose d : ℝ) by
      exact_mod_cast Nat.choose_pos (by omega : d ≤ m+d+c))).mpr
    exact_mod_cast h m
  exact_mod_cast hle

/-- A comparison at all degree cutoffs implies the corresponding
comparison between the leading coefficients of the two counting functions. -/
theorem box_compare {σ : Type*} [Fintype σ] (w v : σ → ℕ)
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i) (a b c : ℕ)
    (h : ∀ m, a * boxCount w m ≤ b * boxCount v (m+c)) :
    a * (∏ i, v i) ≤ b * ∏ i, w i := by
  apply compare_choose (Fintype.card σ) (c + ∑ i, v i)
  intro m
  have hl := (box_bounds w hw m).1
  have hu := (box_bounds v hv (m+c)).2
  calc
    _ ≤ a * (∏ i, v i) * (boxCount w m * ∏ i, w i) := Nat.mul_le_mul_left _ hl
    _ = (a * boxCount w m) * ((∏ i, v i) * ∏ i, w i) := by ac_rfl
    _ ≤ (b * boxCount v (m+c)) * ((∏ i, v i) * ∏ i, w i) := Nat.mul_le_mul_right _ (h m)
    _ = b * (∏ i, w i) * (boxCount v (m+c) * ∏ i, v i) := by ac_rfl
    _ ≤ _ := by
      rw [show m + Fintype.card σ + (c + ∑ i, v i) =
        m+c + (∑ i, v i) + Fintype.card σ by omega]
      exact Nat.mul_le_mul_left _ hu

end XXZ.Step37.WeightedMap
