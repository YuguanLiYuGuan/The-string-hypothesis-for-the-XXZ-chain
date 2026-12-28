import XXZ.PhaseThreeIntegerBoxes
import XXZ.PhaseThreeFixedRank
import Mathlib.Data.Nat.Choose.Central

/-! Step 61, fixed angle, §§1 and 4. The relative loss is uniform across
the central window of b. We allow up to n²+1 copies of the bound (4),
so the same argument applies to the simultaneous constraints in §6. -/

noncomputable section
open Real Filter Finset
open scoped Topology
namespace XXZ.Step61.Fixed

def relativeLoss (n : ℕ) : ℝ :=
  12 * (n : ℝ) ^ 5 * exp (-0.0009 * n)

theorem relativeLoss_zero : Tendsto relativeLoss atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((5 : ℕ) : ℝ) 0.0009
    (by norm_num)).comp tendsto_natCast_atTop_atTop
  unfold relativeLoss
  simpa only [Function.comp_def, Real.rpow_natCast, ← mul_assoc, mul_zero]
    using h.const_mul (12 : ℝ)

private theorem central_lower {n b : ℕ} (hn : 20 ≤ n)
    (hb : 0.24999 * (n : ℝ) ≤ b) (hb' : b ≤ n) :
    exp ((log 2 / 2 - 0.0001) * n) ≤ n * (b.centralBinom : ℝ) := by
  have hb₄ : 4 ≤ b := by
    have : (4 : ℝ) ≤ b := by linarith [show (20 : ℝ) ≤ n by exact_mod_cast hn]
    exact_mod_cast this
  have h := (Nat.four_pow_lt_mul_centralBinom b hb₄).le.trans
    (Nat.mul_le_mul_right b.centralBinom hb')
  refine le_trans ?_ (show (4 : ℝ) ^ b ≤ n * (b.centralBinom : ℝ) by exact_mod_cast h)
  rw [← Real.le_log_iff_exp_le (by positivity), Real.log_pow, Real.log_four_eq]
  have hl := mul_le_mul_of_nonneg_right hb (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  have hu := mul_le_mul_of_nonneg_right log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) n)
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- The 6 n² bits used per row discard a vanishing fraction of d_b even
when n²+1 independent lists of projection coordinates must be handled. -/
theorem loss_le {n b r : ℕ} (hn : 20 ≤ n)
    (hb : 0.24999 * (n : ℝ) ≤ b) (hb' : b ≤ n)
    (hr : (r : ℝ) ≤ (n ^ 2 + 1 : ℝ) * exp ((log 2 / 2 - 0.001) * n)) :
    (6 : ℝ) * n ^ 2 * r ≤ relativeLoss n * b.centralBinom := by
  have hn' : (20 : ℝ) ≤ n := by exact_mod_cast hn
  have hr' := hr.trans (mul_le_mul_of_nonneg_right
    (show (n : ℝ) ^ 2 + 1 ≤ 2 * n ^ 2 by nlinarith) (exp_pos _).le)
  have he : exp ((log 2 / 2 - 0.001) * n) =
      exp (-0.0009 * n) * exp ((log 2 / 2 - 0.0001) * n) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he] at hr'
  refine (mul_le_mul_of_nonneg_left hr' (show (0 : ℝ) ≤ 6 * n ^ 2 by positivity)).trans ?_
  calc
    _ = (12 * (n : ℝ) ^ 4 * exp (-0.0009 * n)) *
         exp ((log 2 / 2 - 0.0001) * n) := by ring
    _ ≤ (12 * (n : ℝ) ^ 4 * exp (-0.0009 * n)) * (n * (b.centralBinom : ℝ)) :=
      mul_le_mul_of_nonneg_left (central_lower hn hb hb') (by positivity)
    _ = _ := by unfold relativeLoss; ring

private theorem window_bounds {n b : ℕ} (hB : (B n : ℝ) ≤ 0.25001 * n)
    (hb : |(b : ℝ) - n / 4| ≤ (n : ℝ) ^ ((2 : ℝ) / 3)) :
    0.24999 * (n : ℝ) ≤ b ∧ b ≤ n := by
  have hc : (n : ℝ) / 4 + (n : ℝ) ^ ((2 : ℝ) / 3) ≤ B n := Nat.le_ceil _
  obtain ⟨hl, hu⟩ := abs_le.mp hb
  refine ⟨by linarith, ?_⟩
  exact Nat.cast_le.mp (show (b : ℝ) ≤ n by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- For all sufficiently large n, the construction is uniform in b, the
choice of input words, and all arrays of at most the stated number of rows.
The output has at least (1-relativeLoss n) d_b independent integer vectors. -/
theorem eventually_smallFamily :
    ∀ᶠ n : ℕ in atTop, ∀ {b : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (A : κ → ι → ℝ),
      |(b : ℝ) - n / 4| ≤ (n : ℝ) ^ ((2 : ℝ) / 3) →
      Fintype.card ι = b.centralBinom →
      (Fintype.card κ : ℝ) ≤ (n ^ 2 + 1 : ℝ) * exp ((log 2 / 2 - 0.001) * n) →
      (∀ j i, |A j i| ≤ 1) →
      ∃ (k : ℕ) (e : Fin k → ι → ℤ),
        (1 - relativeLoss n) * b.centralBinom ≤ (k : ℝ) ∧ SmallFamily n A e := by
  filter_upwards [eventually_ge_atTop 20, eventually_B_le,
    relativeLoss_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with n hn hB hsmall
  intro b ι κ _ _ A hb hd hr hA
  obtain ⟨hl, hu⟩ := window_bounds hB hb
  have hdim : Fintype.card ι ≤ 4 ^ n := by
    rw [hd]
    exact (Nat.centralBinom_le_four_pow b).trans (Nat.pow_le_pow_right (by decide) hu)
  have h := loss_le hn hl hu hr
  have hloss : 6 * n ^ 2 * Fintype.card κ ≤ Fintype.card ι := by
    rw [hd]
    exact_mod_cast h.trans (mul_le_of_le_one_left (by positivity) hsmall.le)
  let k := Fintype.card ι - 6 * n ^ 2 * Fintype.card κ
  obtain ⟨e, he⟩ := exists_smallFamily (k := k) (by omega) hdim A hA
    (by unfold k; omega)
  refine ⟨k, e, ?_, he⟩
  unfold k
  rw [Nat.cast_sub hloss, hd]
  push_cast
  linarith

/-- In particular, the single bad projection can use precisely the block
hypotheses of `eventually_rank_le`. No independent assumption on its rank
or on the fraction of discarded vectors is needed. -/
theorem eventually_smallFamily_of_blocks :
    ∀ᶠ n : ℕ in atTop, ∀ {b : ℕ} {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
      (A : κ → ι → ℝ) (R : τ → ℝ) (q : τ → ℕ),
      |(b : ℝ) - n / 4| ≤ (n : ℝ) ^ ((2 : ℝ) / 3) →
      Fintype.card ι = b.centralBinom →
      (Fintype.card τ : ℝ) ≤ outside n ^ 2 →
      (∀ i, (q i : ℝ) ≤ B n + η * n) →
      (∀ i, R i ≤ blockBound n (q i)) →
      (Fintype.card κ : ℝ) ≤ ∑ i, R i →
      (∀ j i, |A j i| ≤ 1) →
      ∃ (k : ℕ) (e : Fin k → ι → ℤ),
        (1 - relativeLoss n) * b.centralBinom ≤ (k : ℝ) ∧ SmallFamily n A e := by
  filter_upwards [eventually_rank_le, eventually_smallFamily] with n hrank hfamily
  intro b ι κ τ _ _ _ A R q hb hd ht hq hR hr hA
  exact hfamily A hb hd ((hrank _ R q ht hq hR hr).trans
    (le_mul_of_one_le_left (exp_pos _).le (by linarith [sq_nonneg (n : ℝ)]))) hA

end XXZ.Step61.Fixed
