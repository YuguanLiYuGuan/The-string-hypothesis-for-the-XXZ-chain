import XXZ.PhaseThreeWeightEncode

/-! Step 61 fixed, §3. The factor 4^q compensates the hole weight
(1/4)^k on a retained word. We can use the same upper bound
q = B + floor(ηn) for every exterior configuration. -/

noncomputable section
open Finset Filter
namespace XXZ.Step61.Fixed
namespace Weight

theorem middle_weight_le {n : ℕ} (hn : 2*B n ≤ n) (hp : 0 < 3*B n) :
    ∑ s : Kept n, (97/48 : ℝ)^middleWallCount s ≤
      ∑ _j : Sides n, (4 : ℝ)^(B n + ⌊η*n⌋₊) * (1 + 1/4) * lam^(3*B n - 1) := by
  classical
  let q := B n + ⌊η*n⌋₊
  let g (z : Sides n × (Fin (3*B n) → Bool)) :=
    (4 : ℝ)^q * ((97/48 : ℝ)^walls z.2 * (1/4 : ℝ)^ones z.2)
  refine le_trans (b := ∑ z, g z) ?_ ?_
  · refine sum_le_sum_of_injOn (encode hn) (encode_injective hn).injOn
      (subset_univ _) ?_ (fun z _ _ => by unfold g; positivity)
    intro s _
    change _ ≤ (4 : ℝ)^q * ((97/48 : ℝ)^walls (middle hn s) * (1/4 : ℝ)^ones (middle hn s))
    rw [middle_walls]
    have hpw : (4 : ℝ)^ones (middle hn s) ≤ 4^q :=
      pow_le_pow_right₀ (by norm_num) (middle_ones_le hn s)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hpw (by positivity))
    rw [one_div,inv_pow,mul_left_comm, mul_inv_cancel₀ (by positivity),mul_one]
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun j _ => ?_
  unfold g
  rw [← mul_sum,mul_assoc ((4 : ℝ)^q) (1+1/4)]
  exact mul_le_mul_of_nonneg_left (words_bound _ hp) (by positivity)

end Weight

theorem eventually_middle_weight :
    ∀ᶠ n : ℕ in atTop,
      ∃ (τ : Type) (_ : Fintype τ) (q : τ → ℕ),
        (Fintype.card τ : ℝ) ≤ outside n ^ 2 ∧
        (∀ j, (q j : ℝ) ≤ B n + η * n) ∧
        ∑ s : Kept n, (97/48 : ℝ)^middleWallCount s ≤
          ∑ j : τ, (4 : ℝ)^q j * (1 + 1/4) * lam^(3*B n - 1) := by
  filter_upwards [eventually_B_le, eventually_ge_atTop 1] with n hb hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hB : 2*B n ≤ n := by
    have : (2 : ℝ)*B n ≤ n := by linarith
    exact_mod_cast this
  have hp : 0 < B n := by
    unfold B
    exact Nat.ceil_pos.mpr (by positivity)
  refine ⟨Weight.Sides n, inferInstance, fun _ => B n + ⌊η*n⌋₊, ?_, ?_,
    Weight.middle_weight_le hB (by omega)⟩
  · rw [Fintype.card_prod, Nat.cast_mul, Weight.side_card, pow_two]
  intro _
  rw [Nat.cast_add]
  exact add_le_add_right (Nat.floor_le (by unfold η; positivity)) _

end XXZ.Step61.Fixed
