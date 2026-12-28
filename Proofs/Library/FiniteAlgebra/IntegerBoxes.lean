import XXZ.PhaseThreeIntegerCube
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Step 61, fixed angle, §4, equation (6). The rows of A are coordinates
of a projection on the d chosen input words. Only |Aᵢⱼ| ≤ 1 is needed.
The box index has at most 6 n² bits per row, so choosing independent
differences loses at most 6 n² times the number of rows. -/

noncomputable section
open Real Finset
namespace XXZ.Step61.Fixed

variable {ι κ : Type} [Fintype ι]

def coefficient (A : κ → ι → ℝ) (x : ι → ℝ) (j : κ) : ℝ :=
  ∑ i, A j i * x i

theorem vertex_bound (A : κ → ι → ℝ) (hA : ∀ j i, |A j i| ≤ 1)
    (x : ι → Bool) (j : κ) : |coefficient A (vertex x) j| ≤ Fintype.card ι := by
  unfold coefficient
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : ι, (1 : ℝ) := by
      refine sum_le_sum fun i _ => ?_
      cases h : x i <;> simp [vertex, h, hA]
    _ = _ := by simp

private theorem boxes_bound {n : ℕ} (hn : 1 ≤ n) :
    2 * (4 : ℝ) ^ n * exp ((n : ℝ) ^ 2) < 2 ^ (6 * n ^ 2) := by
  rw [← Real.log_lt_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_exp, log_pow, log_pow, log_four_eq]
  push_cast
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hu : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  have hl := mul_le_mul_of_nonneg_right log_two_gt_d9.le (sq_nonneg (n : ℝ))
  have hu' := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) n)
  nlinarith

private def boxIndex {n : ℕ} (hn : 1 ≤ n) (hd : Fintype.card ι ≤ 4 ^ n)
    (A : κ → ι → ℝ) (hA : ∀ j i, |A j i| ≤ 1) (x : ι → Bool) (j : κ) :
    Fin (2 ^ (6 * n ^ 2)) :=
  ⟨⌊(Fintype.card ι + coefficient A (vertex x) j) * exp ((n : ℝ) ^ 2)⌋₊, by
    have h := (abs_le.mp (vertex_bound A hA x j)).2
    apply (Nat.floor_lt' (by positivity)).mpr
    push_cast
    refine lt_of_le_of_lt ?_ (boxes_bound hn)
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    linarith [show (Fintype.card ι : ℝ) ≤ 4 ^ n by exact_mod_cast hd]⟩

private theorem same_box {n : ℕ} (hn : 1 ≤ n) (hd : Fintype.card ι ≤ 4 ^ n)
    (A : κ → ι → ℝ) (hA : ∀ j i, |A j i| ≤ 1) (x y : ι → Bool)
    (h : boxIndex hn hd A hA x = boxIndex hn hd A hA y) (j : κ) :
    |coefficient A (realVector (difference x y)) j| < exp (-((n : ℝ) ^ 2)) := by
  let z := fun w => (Fintype.card ι + coefficient A (vertex w) j) * exp ((n : ℝ) ^ 2)
  have hz : ∀ w, 0 ≤ z w := by
    intro w
    exact mul_nonneg (by linarith [(abs_le.mp (vertex_bound A hA w j)).1]) (exp_pos _).le
  have hfloor : ⌊z x⌋₊ = ⌊z y⌋₊ := congrArg Fin.val (congrFun h j)
  have hv : |z x - z y| < 1 := by
    have hl := Nat.floor_le (hz x)
    have hu := Nat.lt_floor_add_one (z x)
    rw [hfloor] at hl hu
    exact abs_lt.mpr (by constructor <;> linarith [Nat.floor_le (hz y), Nat.lt_floor_add_one (z y)])
  have he : z x - z y =
      coefficient A (realVector (difference x y)) j * exp ((n : ℝ) ^ 2) := by
    rw [realVector_difference]
    unfold z coefficient
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]
    ring
  rw [he, abs_mul, abs_of_pos (exp_pos _)] at hv
  rw [Real.exp_neg, ← one_div, lt_div_iff₀ (exp_pos _)]
  exact hv

variable [Fintype κ]

/-- The integer entries, real linear independence and squared norms in (6).
The coordinates of each vector are indexed by the chosen words. -/
structure SmallFamily {k : ℕ} (n : ℕ) (A : κ → ι → ℝ) (e : Fin k → ι → ℤ) : Prop where
  independent : LinearIndependent ℝ (fun i => realVector (e i))
  entries : ∀ i l, e i l ∈ ({-1, 0, 1} : Set ℤ)
  norm_sq : ∀ i, ∑ l, (realVector (e i) l) ^ 2 ≤ Fintype.card ι
  coordinates : ∀ i j, |coefficient A (realVector (e i)) j| < exp (-((n : ℝ) ^ 2))
  projection_sq : ∀ i, ∑ j, (coefficient A (realVector (e i)) j) ^ 2 ≤
    Fintype.card κ * exp (-((n : ℝ) ^ 2)) ^ 2

theorem exists_smallFamily {n k : ℕ} (hn : 1 ≤ n) (hd : Fintype.card ι ≤ 4 ^ n)
    (A : κ → ι → ℝ) (hA : ∀ j i, |A j i| ≤ 1)
    (hk : 6 * n ^ 2 * Fintype.card κ + k ≤ Fintype.card ι) :
    ∃ e : Fin k → ι → ℤ, SmallFamily n A e := by
  classical
  have hc : Fintype.card (κ → Fin (2 ^ (6 * n ^ 2))) * 2 ^ k ≤ 2 ^ Fintype.card ι := by
    rw [Fintype.card_fun, Fintype.card_fin, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) hk
  obtain ⟨x, y, hxy, hi⟩ := independent_differences (boxIndex hn hd A hA) hc
  have ht := fun i => same_box hn hd A hA (y i) x (hxy i)
  refine ⟨fun i => difference (y i) x, hi, fun i => difference_entry _ _, ?_, ht, ?_⟩
  · intro i
    calc
      _ ≤ ∑ _ : ι, (1 : ℝ) := by
        refine sum_le_sum fun l _ => ?_
        have he := difference_entry (y i) x l
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
        rcases he with h | h | h <;> norm_num [realVector, h]
      _ = _ := by simp
  · intro i
    calc
      _ ≤ ∑ _ : κ, exp (-((n : ℝ) ^ 2)) ^ 2 := by
        refine sum_le_sum fun j _ => ?_
        exact sq_le_sq' (abs_le.mp (ht i j).le).1 (abs_le.mp (ht i j).le).2
      _ = _ := by simp

end XXZ.Step61.Fixed
