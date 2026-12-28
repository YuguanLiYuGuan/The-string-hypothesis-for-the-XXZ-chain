import XXZ.PhaseThreeWindowCount
import XXZ.PhaseThreeIntegerLoss

/-! Step 61 fixed, §1, eq. (2). The central window supplies a proportion
tending to one even after replacing each d_b by the number of independent
integer combinations from §4. -/

noncomputable section
open Finset Filter Real
namespace XXZ.Step61.Fixed
open Step33 Step34 Step37

def centralWindow (n : ℕ) : Finset ℕ :=
  (range (n+1)).filter fun b => 2*b ≤ n ∧ |(b : ℝ) - n/4| ≤ (n:ℝ)^((2:ℝ)/3)

variable {n : ℕ}

theorem centralWindow_card (p : Pairing n) :
    ∑ b ∈ centralWindow n, multiplicity n b * b.centralBinom =
      (univ.filter fun w => (doubles p w).card ∈ centralWindow n).card := by
  rw [← sum_card_fiberwise_eq_card_filter]
  exact sum_congr rfl fun b hb => (count_doubles p (mem_filter.mp hb).2.1).symm

theorem centralWindow_loss (hn : 2 ≤ n) :
    dimR n - (∑ b ∈ centralWindow n, ((multiplicity n b : ℝ) * b.centralBinom)) ≤
      (n:ℝ)^(-(1/3:ℝ)) * dimR n / 8 := by
  let p : Pairing n := Fintype.equivOfCardEq (by simp [mul_comm])
  let W := univ.filter fun w => (doubles p w).card ∈ centralWindow n
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc (w : Word n) (hw : w ∈ Wᶜ) :
      ((n:ℝ)^((2:ℝ)/3))^2 ≤ (((doubles p w).card : ℝ) - n/4)^2 := by
    have hd := card_decomp p w
    have ht : (n:ℝ)^((2:ℝ)/3) < |((doubles p w).card : ℝ) - n/4| := by
      by_contra! h
      exact mem_compl.mp hw (mem_filter.mpr ⟨mem_univ _, mem_filter.mpr
        ⟨mem_range.mpr (by omega), by omega, h⟩⟩)
    simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) ht.le 2
  have h := (sum_le_sum hc).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => sq_nonneg _)).trans (doubles_centered_le p hn))
  have hd : (Fintype.card (Word n) : ℝ) = dimR n := by rw [sector_card]; rfl
  rw [sum_const, nsmul_eq_mul, card_compl, Nat.cast_sub (card_le_univ W), hd] at h
  have he : ((n:ℝ)^((2:ℝ)/3))^2 * (n:ℝ)^(-(1/3:ℝ)) = n := by
    rw [sq, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
    norm_num
  have he' := congrArg (fun u : ℕ => (u:ℝ)) (centralWindow_card p)
  simp only [Nat.cast_sum, Nat.cast_mul] at he'
  rw [he']
  change dimR n - (W.card:ℝ) ≤ _
  apply le_of_mul_le_mul_right _ (show 0 < ((n:ℝ)^((2:ℝ)/3))^2 by positivity)
  refine h.trans (le_of_eq ?_)
  linear_combination -(dimR n / 8) * he

theorem eventually_central_rank {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ → ℕ,
      (∀ b ∈ centralWindow n, (1 - relativeLoss n) * b.centralBinom ≤ (k b : ℝ)) →
        (1 - δ) * dimR n ≤ ∑ b ∈ centralWindow n, (multiplicity n b : ℝ) * k b := by
  have ht := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/3 by norm_num)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < δ by exact hδ)),
    relativeLoss_zero.eventually (gt_mem_nhds (show 0 < δ / 2 by positivity)),
    relativeLoss_zero.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    eventually_ge_atTop 2] with n h1 h2 h3 hn
  intro k hk
  have hd : 0 ≤ dimR n := by unfold dimR; positivity
  change (n:ℝ)^(-(1/3:ℝ)) < δ at h1
  have hm := mul_le_mul_of_nonneg_left (centralWindow_loss hn) (sub_nonneg.mpr h3.le)
  have hp : 0 ≤ relativeLoss n * ((n:ℝ)^(-(1/3:ℝ)) * dimR n) := by
    unfold relativeLoss
    positivity
  have hsum := sum_le_sum fun b hb =>
    mul_le_mul_of_nonneg_left (hk b hb) (Nat.cast_nonneg (α := ℝ) (multiplicity n b))
  refine le_trans ?_ hsum
  have he (b : ℕ) := mul_left_comm (multiplicity n b : ℝ) (1 - relativeLoss n) (b.centralBinom : ℝ)
  simp_rw [he, ← mul_sum]
  linarith only [hm, hp, mul_le_mul_of_nonneg_right h1.le hd,
    mul_le_mul_of_nonneg_right h2.le hd, mul_nonneg hδ.le hd]

end XXZ.Step61.Fixed
