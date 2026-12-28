import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
A local lower bound for K-fold convolutions.

Let q ≥ 0 be a law on ℕ on the scale √ℓ around an integer m: each of the windows [m, m+s) and (m-s, m] with s ≥ a√ℓ has mass at
least 1/4, and the total variation of q is at most T/√ℓ.  Then q ≥ c/√ℓ on an interval of length proportional to √ℓ on each side
of m (`exists_block`).  A convolution of two functions that are bounded below on intervals is bounded below on the sum of the
intervals, shortened at the ends (`conv_lower`).  After a fixed number K of convolutions the interval covers K m, ..., K m + K-1
(`local_lower`).  Neither a limit theorem nor a characteristic function is used.
-/

set_option autoImplicit false

noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Finset

theorem sum_blocks (f : ℕ → ℝ) (w R : ℕ) : ∑ i ∈ range (R * w), f i = ∑ r ∈ range R, ∑ j ∈ range w, f (r * w + j) := by
  induction R with
  | zero => simp
  | succ R ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- The oscillation on a block is at most the total variation on the block. -/
theorem osc_le (q : ℕ → ℝ) (u w : ℕ) {i j : ℕ} (hi : i < w) (hj : j < w) :
    |q (u+i) - q (u+j)| ≤ ∑ l ∈ range w, |q (u+l+1) - q (u+l)| := by
  have key : ∀ {i j : ℕ}, i ≤ j → j < w → |q (u+i) - q (u+j)| ≤ ∑ l ∈ range w, |q (u+l+1) - q (u+l)| := by
    intro i j hij hj
    have h1 : q (u+j) - q (u+i) = ∑ l ∈ Ico i j, (q (u+l+1) - q (u+l)) :=
      (sum_Ico_sub (fun l => q (u+l)) hij).symm
    rw [abs_sub_comm, h1]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun _ _ _ => abs_nonneg _)
    exact mem_range.2 ((mem_Ico.1 hl).2.trans hj)
  rcases le_total i j with h | h
  · exact key h hj
  · rw [abs_sub_comm]; exact key h hi

/-- On one of R consecutive blocks of length w the function is at least 1/R times the mean density minus the total variation. -/
theorem exists_block (q : ℕ → ℝ) (u : ℕ) {w R : ℕ} (hw : 0 < w) (hR : 0 < R) {μ τ : ℝ}
    (h1 : μ ≤ ∑ i ∈ range (R * w), q (u+i)) (h2 : ∑ i ∈ range (R * w), |q (u+i+1) - q (u+i)| ≤ τ) :
    ∃ r < R, ∀ i < w, (μ / w - τ) / R ≤ q (u + r * w + i) := by
  have hR' : (0:ℝ) < R := Nat.cast_pos.2 hR
  have hw' : (0:ℝ) < w := Nat.cast_pos.2 hw
  rw [sum_blocks (fun i => q (u+i))] at h1
  rw [sum_blocks (fun i => |q (u+i+1) - q (u+i)|)] at h2
  obtain ⟨r, hr, h3⟩ : ∃ r ∈ range R, (μ / w - τ) / R ≤
      (∑ j ∈ range w, q (u+(r*w+j))) / w - ∑ j ∈ range w, |q (u+(r*w+j)+1) - q (u+(r*w+j))| := by
    refine exists_le_of_sum_le (nonempty_range_iff.2 hR.ne') ?_
    rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hR'.ne', sum_sub_distrib, ← sum_div]
    exact sub_le_sub (div_le_div_of_nonneg_right h1 hw'.le) h2
  refine ⟨r, mem_range.1 hr, fun i hi => h3.trans ?_⟩
  have h4 : ∀ j ∈ range w, q (u+(r*w+j)) ≤ q (u+r*w+i) + ∑ l ∈ range w, |q (u+r*w+l+1) - q (u+r*w+l)| := fun j hj => by
    have h5 := (abs_le.1 (osc_le q (u+r*w) w (mem_range.1 hj) hi)).2
    rw [← Nat.add_assoc]
    linarith
  have h6 := sum_le_sum h4
  rw [sum_const, card_range, nsmul_eq_mul] at h6
  have h7 : (∑ j ∈ range w, q (u+(r*w+j))) / w ≤ q (u+r*w+i) + ∑ l ∈ range w, |q (u+r*w+l+1) - q (u+r*w+l)| := by
    rw [div_le_iff₀ hw']
    linarith
  simp only [← Nat.add_assoc] at h7 ⊢
  linarith

/-- The convolution of two functions that are bounded below on intervals. -/
theorem conv_lower {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) {s t u w c : ℕ} (hu : c ≤ u) (hw : c ≤ w) {α β : ℝ}
    (h1 : ∀ n, s ≤ n → n < s + u → α ≤ f n) (h2 : ∀ n, t ≤ n → n < t + w → β ≤ g n) (hβ : 0 ≤ β)
    {n : ℕ} (hn : s + t + c ≤ n) (hn' : n + c < s + t + u + w) :
    c * (α * β) ≤ ∑ p ∈ antidiagonal n, f p.1 * g p.2 := by
  let j₀ := max t (n + 1 - s - u)
  have hj : ∀ i < c, t ≤ j₀ + i ∧ j₀ + i < t + w ∧ s + (j₀ + i) ≤ n ∧ n < s + u + (j₀ + i) := fun i hi => by
    have h3 : j₀ = max t (n + 1 - s - u) := rfl
    rcases max_cases t (n + 1 - s - u) with h | h <;> omega
  let e : ℕ → ℕ × ℕ := fun i => (n - (j₀ + i), j₀ + i)
  have he : Set.InjOn e (range c) := fun i _ j _ hij => by
    have := congrArg Prod.snd hij
    simp only [e] at this
    omega
  have hS : (range c).image e ⊆ antidiagonal n := fun p hp => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
    have := hj i (mem_range.1 hi)
    rw [mem_antidiagonal]
    simp only [e]
    omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hS fun p _ _ => mul_nonneg (hf _) (hg _))
  rw [sum_image he, ← nsmul_eq_mul]
  conv_lhs => rw [← card_range c]
  refine card_nsmul_le_sum _ _ _ fun i hi => ?_
  have h3 := hj i (mem_range.1 hi)
  change α * β ≤ f (n - (j₀ + i)) * g (j₀ + i)
  exact mul_le_mul (h1 _ (by omega) (by omega)) (h2 _ h3.1 h3.2.1) hβ (hf _)

/-- Repeated convolution with a function that is at least ε on the two intervals [s₁, s₁+4c) and [s₂, s₂+4c): the lower bound on
an interval of length 2c(i+j+1) that starts at i s₁ + j s₂ + (i+j-1)c. -/
theorem iterate_lower {q : ℕ → ℝ} {Q : ℕ → ℕ → ℝ} {κ ε : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hq : ∀ n, 0 ≤ q n)
    (hQ : ∀ k n, 0 ≤ Q k n) (h1 : ∀ n, q n ≤ Q 1 n)
    (h2 : ∀ k, 1 ≤ k → ∀ n, κ * ∑ p ∈ antidiagonal n, Q k p.1 * q p.2 ≤ Q (k+1) n) {s₁ s₂ c : ℕ}
    (hs₁ : ∀ n, s₁ ≤ n → n < s₁ + 4*c → ε ≤ q n) (hs₂ : ∀ n, s₂ ≤ n → n < s₂ + 4*c → ε ≤ q n) (k : ℕ) :
    ∀ i j, i + j = k + 1 → ∀ n, i*s₁ + j*s₂ + (k+1)*c ≤ n + c → n + c < i*s₁ + j*s₂ + (k+1)*c + 2*c*(k+2) →
      (κ*ε*c)^(k+1) ≤ c * Q (k+1) n := by
  induction k with
  | zero =>
    intro i j hij n h3 h4
    have h5 : ε ≤ q n := by
      rcases Nat.eq_zero_or_pos i with h | h
      · obtain rfl : j = 1 := by omega
        subst h
        exact hs₂ n (by omega) (by omega)
      · obtain rfl : i = 1 := by omega
        obtain rfl : j = 0 := by omega
        exact hs₁ n (by omega) (by omega)
    rw [zero_add, pow_one]
    calc κ*ε*c ≤ 1*ε*c := by gcongr
      _ = c * ε := by ring
      _ ≤ c * Q 1 n := by gcongr; exact h5.trans (h1 n)
  | succ k ih =>
    intro i j hij n h3 h4
    rcases Nat.eq_zero_or_pos c with hc | hc
    · subst hc
      simp
    have hc' : (0:ℝ) < c := Nat.cast_pos.2 hc
    have key : ∀ s, (∀ n, s ≤ n → n < s + 4*c → ε ≤ q n) → ∀ i' j', i' + j' = k + 1 →
        i'*s₁ + j'*s₂ + s = i*s₁ + j*s₂ → (κ*ε*c)^(k+1+1) ≤ c * Q (k+1+1) n := by
      intro s hs i' j' hij' he
      have e1 : 2*c*(k+1+2) = 2*c*(k+2) + 2*c := by ring
      have e2 : (k+1+1)*c = (k+1)*c + c := by ring
      obtain ⟨a, ha⟩ : ∃ a, a + c = i'*s₁ + j'*s₂ + (k+1)*c := ⟨i'*s₁ + j'*s₂ + k*c, by ring⟩
      have h5 := conv_lower (hQ (k+1)) hq (s := a) (t := s) (u := 2*c*(k+2)) (w := 4*c) (c := c) (by nlinarith) (by omega)
        (α := (κ*ε*c)^(k+1)/c) (β := ε)
        (fun n h6 h7 => by
          rw [div_le_iff₀ hc']
          exact (ih i' j' hij' n (by omega) (by omega)).trans_eq (mul_comm _ _)) hs hε (n := n) (by omega) (by omega)
      have h6 := mul_le_mul_of_nonneg_left h5 hκ.le
      calc (κ*ε*c)^(k+1+1) = c * (κ * (c * ((κ*ε*c)^(k+1)/c * ε))) := by field_simp; ring
        _ ≤ c * Q (k+1+1) n := mul_le_mul_of_nonneg_left (h6.trans (h2 (k+1) (by omega) n)) hc'.le
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
      exact key s₁ hs₁ i' 0 (by omega) (by ring)
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' h
      exact key s₂ hs₂ i j' (by omega) (by ring)

/-- A discrete intermediate value: some i s₁ + j s₂, i + j = K, is close to a value between K s₁ and K s₂. -/
theorem exists_mix {s₁ s₂ d K x : ℕ} (hd : s₂ ≤ s₁ + d) (h1 : K * s₁ ≤ x) (h2 : x < K * s₂ + d) :
    ∃ i j, i + j = K ∧ i*s₁ + j*s₂ ≤ x ∧ x < i*s₁ + j*s₂ + d := by
  induction K generalizing x with
  | zero => exact ⟨0, 0, rfl, by omega, by omega⟩
  | succ K ih =>
    by_cases h : (K+1)*s₂ ≤ x
    · exact ⟨0, K+1, by omega, by omega, by omega⟩
    · have h3 : (K+1)*s₁ = K*s₁ + s₁ := by ring
      have h4 : (K+1)*s₂ = K*s₂ + s₂ := by ring
      obtain ⟨i, j, h5, h6, h7⟩ := ih (x := x - s₁) (by omega) (by omega)
      refine ⟨i+1, j, by omega, ?_, ?_⟩ <;> rw [show (i+1)*s₁ = i*s₁ + s₁ by ring] <;> omega

/-- **A local lower bound for convolutions.** -/
theorem local_lower {a T κ θ : ℝ} (ha : 0 < a) (hT : 0 ≤ T) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hθ : 0 < θ) :
    ∃ (K : ℕ) (δ : ℝ) (l₀ : ℕ), 0 < K ∧ 0 < δ ∧ ∀ l : ℕ, l₀ ≤ l → ∀ (q : ℕ → ℝ) (Q : ℕ → ℕ → ℝ) (m : ℕ), θ * l ≤ m →
      (∀ n, 0 ≤ q n) → (∀ k n, 0 ≤ Q k n) → (∀ n, q n ≤ Q 1 n) →
      (∀ k, 1 ≤ k → ∀ n, κ * ∑ p ∈ antidiagonal n, Q k p.1 * q p.2 ≤ Q (k+1) n) →
      (∀ s : ℕ, a * Real.sqrt l ≤ s → 1/4 ≤ ∑ i ∈ range s, q (m+i)) →
      (∀ s u : ℕ, a * Real.sqrt l ≤ s → u + s = m + 1 → 1/4 ≤ ∑ i ∈ range s, q (u+i)) →
      (∀ u s : ℕ, ∑ i ∈ range s, |q (u+i+1) - q (u+i)| ≤ T / Real.sqrt l) →
      ∀ M, K * m ≤ M → M < K * m + K → δ / Real.sqrt l ≤ Q K M := by
  obtain ⟨R, hR⟩ := exists_nat_gt (8*a*(T+1))
  have hR0 : (0:ℝ) < R := lt_of_le_of_lt (by positivity) hR
  have hR1 : 0 < R := Nat.cast_pos.1 hR0
  let ε₀ := a / (4*R)
  have hε₀ : 0 < ε₀ := by positivity
  -- lengths for which the blocks fit
  obtain ⟨l₀, hl₀⟩ := exists_nat_gt (max (1/ε₀^2) (max 1 ((2*a/θ)^2)))
  refine ⟨4*R, (κ*(1/R)*ε₀)^(4*R)/(2*ε₀), l₀, by omega, by positivity, ?_⟩
  intro l hl q Q m hm hq hQ h1 h2 h3 h4 h5 M hM hM'
  have hl' : max (1/ε₀^2) (max 1 ((2*a/θ)^2)) < (l:ℝ) := hl₀.trans_le (Nat.cast_le.2 hl)
  have hl1 : 1/ε₀^2 < (l:ℝ) := (le_max_left _ _).trans_lt hl'
  have hl2 : (1:ℝ) < l := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hl'
  have hl3 : (2*a/θ)^2 < (l:ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hl'
  let S := Real.sqrt l
  have hS : 0 < S := Real.sqrt_pos.2 (by linarith)
  have hSS : S * S = l := Real.mul_self_sqrt (by linarith)
  have hS1 : 1 ≤ ε₀ * S := by
    have h6 : 1/ε₀ < S := Real.lt_sqrt_of_sq_lt (by rwa [div_pow, one_pow])
    rw [div_lt_iff₀ hε₀] at h6
    linarith
  -- the length of a quarter of a block
  let c := ⌈ε₀ * S⌉₊
  have hc1 : ε₀ * S ≤ c := Nat.le_ceil _
  have hc2 : (c:ℝ) ≤ 2 * (ε₀ * S) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ ε₀ * S by positivity)
    linarith
  have hc0' : (0:ℝ) < c := lt_of_lt_of_le (by positivity) hc1
  have hc0 : 0 < c := Nat.cast_pos.1 hc0'
  have hw : 0 < 4*c := by omega
  have hs : a * S ≤ ((R*(4*c) : ℕ) : ℝ) := by
    push_cast
    calc a * S = R * (4 * (ε₀ * S)) := by simp only [ε₀]; field_simp
      _ ≤ _ := by gcongr
  have hmR : R*(4*c) ≤ m + 1 := by
    have h6 : ((R*(4*c) : ℕ) : ℝ) ≤ 2*a*S := by
      push_cast
      calc (R:ℝ) * (4*c) ≤ R * (4 * (2 * (ε₀ * S))) := by gcongr
        _ = 2*a*S := by simp only [ε₀]; field_simp
    have h7 : 2*a*S ≤ θ * l := by
      have h8 : 2*a/θ ≤ S := (Real.lt_sqrt_of_sq_lt hl3).le
      rw [div_le_iff₀ hθ] at h8
      calc 2*a*S ≤ S*θ*S := by gcongr
        _ = θ * l := by rw [← hSS]; ring
    have h9 : ((R*(4*c) : ℕ) : ℝ) ≤ m := h6.trans (h7.trans hm)
    exact (Nat.cast_le.1 h9).trans (Nat.le_succ m)
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le' hmR
  -- the lower bound on a block
  have hb : ∀ {x : ℝ}, 1 ≤ x → (1/R)/S * x ≤ (1/4/((4*c : ℕ):ℝ) - T/S)/R * x := by
    intro x hx
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    rw [div_right_comm]
    refine div_le_div_of_nonneg_right ?_ hR0.le
    have h6 : (T+1)/S ≤ 1/4/((4*c : ℕ):ℝ) := by
      push_cast
      rw [div_div, div_le_div_iff₀ hS (by positivity)]
      calc (T+1) * (4*(4*c)) ≤ (T+1) * (4*(4*(2*(ε₀*S)))) := by gcongr
        _ = 8*a*(T+1)/R * S := by simp only [ε₀]; field_simp; ring
        _ ≤ 1 * S := by
          gcongr
          rw [div_le_one hR0]
          exact hR.le
    have h7 : (T+1)/S = T/S + 1/S := by ring
    linarith
  obtain ⟨r₁, hr₁, hb₁⟩ := exists_block q u hw hR1 (h4 _ u hs hu.symm) (h5 u _)
  obtain ⟨r₂, hr₂, hb₂⟩ := exists_block q m hw hR1 (h3 _ hs) (h5 m _)
  have hb' := hb le_rfl
  rw [mul_one, mul_one] at hb'
  have hr₁' : r₁*(4*c) + 4*c ≤ R*(4*c) := by nlinarith
  have hr₂' : r₂*(4*c) + 4*c ≤ R*(4*c) := by nlinarith
  have hs₁ : ∀ n, u + r₁*(4*c) ≤ n → n < u + r₁*(4*c) + 4*c → (1/R)/S ≤ q n := fun n h6 h7 => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h6
    exact hb'.trans (hb₁ i (by omega))
  have hs₂ : ∀ n, m + r₂*(4*c) ≤ n → n < m + r₂*(4*c) + 4*c → (1/R)/S ≤ q n := fun n h6 h7 => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h6
    exact hb'.trans (hb₂ i (by omega))
  -- the choice of the numbers of the two blocks
  have e1 : 4*R*(4*c) = 16*(R*c) := by ring
  have hx : 4*R*c ≤ M + c := by nlinarith
  obtain ⟨i, j, hij, h6, h7⟩ := exists_mix (s₁ := u + r₁*(4*c)) (s₂ := m + r₂*(4*c)) (d := 2*c*(4*R+1)) (K := 4*R)
    (x := M + c - 4*R*c) (by nlinarith) (by
      have h8 : 4*R*(u + r₁*(4*c)) + 4*R*(4*c) ≤ 4*R*(m+1) := by
        have h9 : u + r₁*(4*c) + 4*c ≤ m + 1 := by omega
        calc _ = 4*R*(u + r₁*(4*c) + 4*c) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ h9
      have h9 : 4*R*(m+1) = 4*R*m + 4*R := by ring
      have h10 : 4*R ≤ 4*R*c := Nat.le_mul_of_pos_right _ hc0
      have h11 : 4*R*(4*c) = 4*(4*R*c) := by ring
      omega) (by
      have h8 : 4*R*(m + r₂*(4*c)) = 4*R*m + 4*R*(r₂*(4*c)) := by ring
      have h9 : 2*c*(4*R+1) = 2*(4*R*c) + 2*c := by ring
      have h10 : 4*R ≤ 4*R*c := Nat.le_mul_of_pos_right _ hc0
      omega)
  obtain ⟨k, hk⟩ : ∃ k, 4*R = k+1 := ⟨4*R-1, by omega⟩
  have h8 := iterate_lower hκ hκ1 (by positivity : 0 ≤ (1/(R:ℝ))/S) hq hQ h1 h2 hs₁ hs₂ k i j (by omega) M
    (by rw [← hk]; omega) (by rw [← hk, show k + 2 = 4*R+1 by omega]; omega)
  rw [← hk] at h8
  have h9 : κ*(1/R)*ε₀ ≤ κ*(1/R/S)*c := by
    calc κ*(1/R)*ε₀ = κ*(1/R/S)*(ε₀*S) := by field_simp
      _ ≤ _ := by gcongr
  have h10 : (κ*(1/R)*ε₀)^(4*R) ≤ 2*(ε₀*S) * Q (4*R) M :=
    (pow_le_pow_left₀ (by positivity) h9 _).trans (h8.trans (mul_le_mul_of_nonneg_right hc2 (hQ _ _)))
  rw [div_div, div_le_iff₀ (by positivity)]
  calc _ ≤ 2*(ε₀*S) * Q (4*R) M := h10
    _ = _ := by ring

/-- The windows of `local_lower` from a median m and the first absolute moment about some μ. -/
theorem window {q : ℕ → ℝ} (hq : ∀ n, 0 ≤ q n) {L : ℕ} {μ A : ℝ} (hA : 0 < A)
    (hμ : ∑ k ∈ range (L+1), |(k:ℝ) - μ| * q k ≤ A) {m : ℕ} (hl : 1/2 ≤ ∑ k ∈ range (L+1), if k ≤ m then q k else 0)
    (hr : 1/2 ≤ ∑ k ∈ range (L+1), if m ≤ k then q k else 0) {s : ℕ} (hs : 12 * A ≤ s) :
    1/4 ≤ ∑ i ∈ range s, q (m+i) ∧ ∀ u, u + s = m + 1 → 1/4 ≤ ∑ i ∈ range s, q (u+i) := by
  have hm : |(m:ℝ) - μ| ≤ 2 * A := by
    rcases le_total μ m with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      have h1 : ((m:ℝ) - μ) * (∑ k ∈ range (L+1), if m ≤ k then q k else 0) ≤ A := by
        rw [mul_sum]
        refine le_trans (sum_le_sum fun k _ => ?_) hμ
        split_ifs with h2
        · have h3 : (m:ℝ) ≤ k := Nat.cast_le.2 h2
          exact mul_le_mul_of_nonneg_right ((by linarith : (m:ℝ) - μ ≤ k - μ).trans (le_abs_self _)) (hq k)
        · rw [mul_zero]; exact mul_nonneg (abs_nonneg _) (hq k)
      nlinarith
    · rw [abs_of_nonpos (sub_nonpos.2 h)]
      have h1 : (μ - (m:ℝ)) * (∑ k ∈ range (L+1), if k ≤ m then q k else 0) ≤ A := by
        rw [mul_sum]
        refine le_trans (sum_le_sum fun k _ => ?_) hμ
        split_ifs with h2
        · have h3 : (k:ℝ) ≤ m := Nat.cast_le.2 h2
          exact mul_le_mul_of_nonneg_right ((by linarith : μ - (m:ℝ) ≤ -(k - μ)).trans (neg_le_abs _)) (hq k)
        · rw [mul_zero]; exact mul_nonneg (abs_nonneg _) (hq k)
      nlinarith
  have hm' := abs_le.1 hm
  have key : ∀ (P : ℕ → Prop) [DecidablePred P] (u : ℕ), 1/2 ≤ (∑ k ∈ range (L+1), if P k then q k else 0) →
      (∀ k, P k → (u ≤ k ∧ k < u + s) ∨ 10 * A ≤ |(k:ℝ) - μ|) → 1/4 ≤ ∑ i ∈ range s, q (u+i) := by
    intro P _ u h1 h2
    have h3 : ∀ k ∈ range (L+1), (if P k then q k else 0) ≤
        (if k ∈ Ico u (u+s) then q k else 0) + |(k:ℝ) - μ| * q k / (10*A) := fun k _ => by
      have h4 : 0 ≤ |(k:ℝ) - μ| * q k / (10*A) := div_nonneg (mul_nonneg (abs_nonneg _) (hq k)) (by positivity)
      have h5 : 0 ≤ (if k ∈ Ico u (u+s) then q k else 0) := by split_ifs; exacts [hq k, le_rfl]
      split_ifs with h6 h7
      · linarith
      · rcases h2 k h6 with h8 | h8
        · exact absurd (mem_Ico.2 h8) h7
        · rw [zero_add, le_div_iff₀ (by positivity), mul_comm]
          exact mul_le_mul_of_nonneg_right h8 (hq k)
      · linarith [hq k]
      · linarith
    have h4 := h1.trans (sum_le_sum h3)
    rw [sum_add_distrib, ← sum_div, ← sum_filter] at h4
    have h5 : (∑ k ∈ range (L+1), |(k:ℝ) - μ| * q k) / (10*A) ≤ 1/4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h6 : ∑ k ∈ range (L+1) with k ∈ Ico u (u+s), q k ≤ ∑ k ∈ Ico u (u+s), q k :=
      sum_le_sum_of_subset_of_nonneg (fun k hk => (mem_filter.1 hk).2) fun k _ _ => hq k
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at h6
    linarith
  refine ⟨key (fun k => m ≤ k) m hr fun k hk => ?_, fun u hu => key (fun k => k ≤ m) u hl fun k hk => ?_⟩
  · by_cases h : k < m + s
    · exact Or.inl ⟨hk, h⟩
    · have h1 : (m:ℝ) + s ≤ k := by exact_mod_cast not_lt.1 h
      exact Or.inr ((by linarith : 10 * A ≤ (k:ℝ) - μ).trans (le_abs_self _))
  · by_cases h : u ≤ k
    · exact Or.inl ⟨h, by omega⟩
    · have h1 : (k:ℝ) + s ≤ m := by exact_mod_cast (by omega : k + s ≤ m)
      exact Or.inr ((by linarith : 10 * A ≤ -((k:ℝ) - μ)).trans (neg_le_abs _))

#print axioms local_lower
#print axioms window
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
