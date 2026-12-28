import AnnalsGibbs.ClaudeTBAGap
import AnnalsGibbs.ClaudeTBAPlaneX
import AnnalsGibbs.ClaudeTBAScatI
import AnnalsGibbs.ClaudeTBADecay
import AnnalsGibbs.ClaudeTBAPlaneZero

/-!
The quadratic form on the rows 1, …, t of an infinite table when t ends a run, and uniqueness of the potentials with square
integrable deviations (08_easyplane.tex:419-436).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal NNReal Classical

namespace XXZ.AnnalsGibbs.TBA.Plane
variable {α : ℝ} {N : ℕ∞} {φ : ℕ → ℝ → ℝ}

/-! ### The estimate for sequences of norms -/

/-- `gap_seq` on the rows 1, …, t with d_j > 0. -/
theorem prefix_seq {t : ℕ} (hd : ∀ j, 1 ≤ j → j ≤ t → 0 < (row α j).d) (n P D : ℕ → ℝ)
    (hP : ∀ j, 2 ≤ j → j ≤ t → P j ≤ 1/2 * (n j * n (j-1)))
    (hD : ∀ j, 1 ≤ j → j ≤ t → (row α j).sw → D j ≤ 1/2 * (n j * n j)) :
    ∀ s, s + 1 ≤ t → 1/2 * (∑ j ∈ Finset.range (s+1), if Starts α j then n (j+1) ^ 2 else (n j - n (j+1)) ^ 2) +
        (1/2 - if (row α (s+1)).sw then 1/2 else 0) * n (s+1) ^ 2 ≤
      ∑ j ∈ Finset.range (s+1), (n (j+1) ^ 2 - (if 1 ≤ j then ((row α (j+1)).σ * (row α j).σ + 1) * P (j+1) else 0) -
        if (row α (j+1)).sw then D (j+1) else 0) := by
  intro s
  induction s with
  | zero =>
    intro h1
    rw [Finset.sum_range_one, Finset.sum_range_one, ite_eq_left (show Starts α 0 from Or.inl rfl),
      ite_eq_right (show ¬ (1 ≤ 0) by norm_num)]
    by_cases h2 : (row α (0+1)).sw
    · have := hD (0+1) (by norm_num) h1 h2
      rw [ite_eq_left h2, ite_eq_left h2]; nlinarith
    · rw [ite_eq_right h2, ite_eq_right h2]; nlinarith
  | succ s ih =>
    intro h1
    rw [Finset.sum_range_succ, Finset.sum_range_succ _ (s+1), mul_add]
    have i1 := ih (by omega)
    have hd' := hd (s+1) (by omega) (by omega)
    have hσ := sg_sq α (s+1)
    have e : row α (s+1+1) = (row α (s+1)).next := rfl
    have hp := hP (s+1+1) (by omega) h1
    rw [Nat.add_sub_cancel] at hp
    have key : 1/2 * (if Starts α (s+1) then n (s+1+1) ^ 2 else (n (s+1) - n (s+1+1)) ^ 2) - n (s+1+1) ^ 2 / 2 ≤
        (1/2 - if (row α (s+1)).sw then 1/2 else 0) * n (s+1) ^ 2 -
          (if 1 ≤ s + 1 then ((row α (s+1+1)).σ * (row α (s+1)).σ + 1) * P (s+1+1) else 0) := by
      rw [ite_eq_left (show 1 ≤ s + 1 by omega)]
      by_cases hs : (row α (s+1)).sw
      · have hσ' : (row α (s+1+1)).σ = -(row α (s+1)).σ := by rw [e, Step.next_sw _ hs.2]
        rw [ite_eq_left (show Starts α (s+1) from Or.inr hs), ite_eq_left hs, hσ']
        have : (-(row α (s+1)).σ * (row α (s+1)).σ + 1) = 0 := by linarith
        rw [this]; norm_num; linarith
      · have hσ' : (row α (s+1+1)).σ = (row α (s+1)).σ := by
          rw [e, Step.next_not _ fun h3 => hs ⟨hd', h3⟩]
        have hS : ¬ Starts α (s+1) := by
          rintro (h3 | h3)
          · omega
          · exact hs h3
        rw [ite_eq_right hS, ite_eq_right hs, hσ', hσ]
        nlinarith
    have last : (1/2 - if (row α (s+1+1)).sw then 1/2 else 0) * n (s+1+1) ^ 2 + n (s+1+1) ^ 2 / 2 ≤
        n (s+1+1) ^ 2 - if (row α (s+1+1)).sw then D (s+1+1) else 0 := by
      by_cases h2 : (row α (s+1+1)).sw
      · have := hD (s+1+1) (by omega) h1 h2
        rw [ite_eq_left h2, ite_eq_left h2]; nlinarith
      · rw [ite_eq_right h2, ite_eq_right h2]; nlinarith
    linarith

/-! ### The form on the rows 1, …, t -/

/-- Real functions as complex functions. -/
def cx (φ : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) : ℂ := (φ j x : ℂ)

theorem nrm_cx (φ : ℕ → ℝ → ℝ) (j : ℕ) : nrm (cx φ j) = √(∫ x, φ j x ^ 2) := by
  unfold nrm cx
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem nrm_cx_sq (φ : ℕ → ℝ → ℝ) (j : ℕ) : nrm (cx φ j) ^ 2 = ∫ x, φ j x ^ 2 := by
  rw [nrm_cx, Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]

theorem rpair_le {k : ℝ → ℝ} (h : Half k) (hφ : ∀ j, MemLp (φ j) 2) (i j : ℕ) :
    ∫ x, φ i x * conv k (φ j) x ≤ 1/2 * (nrm (cx φ i) * nrm (cx φ j)) := by
  rw [nrm_cx, nrm_cx]
  exact le_of_young (integral_nonneg fun x => sq_nonneg _) (integral_nonneg fun x => sq_nonneg _)
    fun s hs => h.young (hφ i) (hφ j) hs

/-- **(4.26) on a prefix** (08_easyplane.tex:419-421): if row t < N ends a run then
½ Σ_{runs in [1,t]} (‖Y_r‖² + Σ (‖Y_i‖ - ‖Y_{i+1}‖)²) ≤ Σ_{j≤t} ⟨Y_j, Y_j - (𝒦Y)_j⟩ + ½ ‖Y_t‖ ‖Y_{t+1}‖. -/
theorem prefix_gap (hL : IsLen α N) (hφ : ∀ j, MemLp (φ j) 2) {t : ℕ} (h1 : 1 ≤ t) (ht : (t:ℕ∞) < N)
    (hs : (row α t).sw) : gapSum α t (cx φ) ≤
      (∑ j ∈ Finset.range t, ∫ x, φ (j+1) x * (φ (j+1) x - KP α N φ (j+1) x)) +
        1/2 * (nrm (cx φ t) * nrm (cx φ (t+1))) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hle : ∀ j, j ≤ s + 1 → (j:ℕ∞) < N := fun j hj => lt_of_le_of_lt (by exact_mod_cast hj) ht
  have hc : ∀ j, 1 ≤ j → j ≤ s + 1 + 1 → 0 < (row α j).c := fun j a1 a2 => by
    rcases Nat.lt_or_ge (s+1) j with h3 | h3
    · obtain rfl : j = s + 1 + 1 := by omega
      exact hL.c_pos a1 (hL.succ_le ht)
    · exact hL.c_pos a1 (hle j h3).le
  set P : ℕ → ℝ := fun j => ∫ x, φ j x * conv (sP (row α j).c) (φ (j-1)) x with hPdef
  set D : ℕ → ℝ := fun j => ∫ x, φ j x * conv (dP (row α j).c (row α j).d) (φ j) x with hDdef
  have g := prefix_seq (fun j a1 a2 => hL.d_pos j a1 (hle j a2)) (fun j => nrm (cx φ j)) P D
    (fun j a1 a2 => rpair_le (half_sP (hc j (by omega) (by omega))) hφ j (j-1))
    (fun j a1 a2 a3 => rpair_le (half_dP (hc j a1 (by omega)) a3.1) hφ j j) s le_rfl
  rw [ite_eq_left hs, sub_self, zero_mul, add_zero] at g
  refine le_trans (le_of_eq rfl) (g.trans ?_)
  -- the rows of the form
  have e1 : ∀ j ∈ Finset.range (s+1), ∫ x, φ (j+1) x * (φ (j+1) x - KP α N φ (j+1) x) = nrm (cx φ (j+1)) ^ 2 -
      ((if 2 ≤ j + 1 then (row α (j+1)).σ * (row α (j+1-1)).σ * P (j+1) else 0) + P (j+1+1) +
        (if (row α (j+1)).sw then D (j+1) else 0)) := fun j hj => by
    have hj' : j + 1 ≤ s + 1 := by have := Finset.mem_range.1 hj; omega
    obtain ⟨a1, b1⟩ := KP_pair hL hφ (hφ (j+1)) (show 1 ≤ j+1 by omega) (hle _ hj').le
    rw [ite_eq_left (hle _ hj')] at b1
    have h2 : ∫ x, φ (j+1) x * conv (sP (row α (j+1+1)).c) (φ (j+1+1)) x = P (j+1+1) :=
      (half_sP (hc (j+1+1) (by omega) (by omega))).pair_symm (hφ _) (hφ _)
    rw [h2] at b1
    rw [← b1, nrm_cx_sq, ← integral_sub (hφ _).integrable_sq a1]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [Finset.sum_congr rfl e1]
  have e3 : ∑ j ∈ Finset.range (s+1), P (j+1+1) =
      (∑ j ∈ Finset.range (s+1), (if 1 ≤ j then P (j+1) else 0)) + P (s+1+1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun j => if 1 ≤ j then P (j+1) else 0), ite_eq_right (by norm_num),
      add_zero]
    congr 1
  have e4 : ∑ j ∈ Finset.range (s+1), (if 1 ≤ j then ((row α (j+1)).σ * (row α j).σ + 1) * P (j+1) else 0) =
      ∑ j ∈ Finset.range (s+1), (if 2 ≤ j + 1 then (row α (j+1)).σ * (row α (j+1-1)).σ * P (j+1) else 0) +
      ∑ j ∈ Finset.range (s+1), (if 1 ≤ j then P (j+1) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.add_sub_cancel]
    by_cases h3 : 1 ≤ j
    · rw [ite_eq_left h3, ite_eq_left (by omega), ite_eq_left h3]; ring
    · rw [ite_eq_right h3, ite_eq_right (by omega), ite_eq_right h3]; ring
  have e5 : P (s+1+1) ≤ 1/2 * (nrm (cx φ (s+1)) * nrm (cx φ (s+1+1))) := by
    have := rpair_le (half_sP (hc (s+1+1) (by omega) le_rfl)) hφ (s+1+1) (s+1)
    rw [mul_comm (nrm (cx φ (s+1)))]
    exact this
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, e3, e4]
  linarith

/-- ‖Y_j‖² ≤ 2 j · (the sum on the right of (4.26) up to t) for j ≤ t. -/
theorem gapSum_ge {t j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ t) (Y : ℕ → ℝ → ℂ) : nrm (Y j) ^ 2 ≤ 2 * j * gapSum α t Y := by
  set S : ℕ → ℝ := fun j => if Starts α j then nrm (Y (j+1)) ^ 2 else (nrm (Y j) - nrm (Y (j+1))) ^ 2 with hS
  have hS0 : ∀ j, 0 ≤ S j := fun j => by simp only [hS]; split_ifs <;> positivity
  have step : ∀ s, nrm (Y (s+1)) ≤ ∑ j ∈ Finset.range (s+1), √(S j) := by
    intro s
    induction s with
    | zero =>
      rw [Finset.sum_range_one]
      simp only [hS]
      rw [ite_eq_left (show Starts α 0 from Or.inl rfl), Real.sqrt_sq (nrm_nonneg _)]
    | succ s ih =>
      rw [Finset.sum_range_succ]
      by_cases h3 : Starts α (s+1)
      · have e : √(S (s+1)) = nrm (Y (s+1+1)) := by
          simp only [hS]; rw [ite_eq_left h3, Real.sqrt_sq (nrm_nonneg _)]
        rw [e]
        have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range (s+1)) => Real.sqrt_nonneg (S j)
        linarith
      · have e : √(S (s+1)) = |nrm (Y (s+1)) - nrm (Y (s+1+1))| := by
          simp only [hS]; rw [ite_eq_right h3, Real.sqrt_sq_eq_abs]
        rw [e]
        have := neg_abs_le (nrm (Y (s+1)) - nrm (Y (s+1+1)))
        linarith
  obtain ⟨s, rfl⟩ : ∃ s, j = s + 1 := ⟨j - 1, by omega⟩
  have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.range (s+1)) (f := fun j => √(S j))
  rw [Finset.card_range] at h3
  have h4 : ∑ j ∈ Finset.range (s+1), S j ≤ ∑ j ∈ Finset.range t, S j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h2) fun _ _ _ => hS0 _
  have e : gapSum α t Y = 1/2 * ∑ j ∈ Finset.range t, S j := rfl
  rw [e]
  calc _ ≤ (∑ j ∈ Finset.range (s+1), √(S j)) ^ 2 := pow_le_pow_left₀ (nrm_nonneg _) (step s) 2
    _ ≤ _ := h3
    _ = ((s+1:ℕ):ℝ) * ∑ j ∈ Finset.range (s+1), S j := by
      congr 1; exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hS0 j)
    _ ≤ ((s+1:ℕ):ℝ) * ∑ j ∈ Finset.range t, S j := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
    _ = _ := by ring

theorem gapSum_mono (Y : ℕ → ℝ → ℂ) : Monotone fun t => gapSum α t Y := fun s t h => by
  unfold gapSum
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => ?_
  split_ifs <;> positivity

theorem gapSum_nonneg (t : ℕ) (Y : ℕ → ℝ → ℂ) : 0 ≤ gapSum α t Y := by
  unfold gapSum
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => ?_)
  split_ifs <;> positivity

/-- **The boundary terms tend to zero** (08_easyplane.tex:421-424): if the norms ‖Y_j‖ are bounded and
the sum on the right of (4.26) through every run end t is at most ½ ‖Y_t‖ ‖Y_{t+1}‖, then all Y_j vanish. -/
theorem vanish (hL : IsLen α ⊤) {Y : ℕ → ℝ → ℂ} {M : ℝ} (hM : ∀ j, 1 ≤ j → nrm (Y j) ≤ M)
    (h : ∀ t, 1 ≤ t → (row α t).sw → gapSum α t Y ≤ 1/2 * (nrm (Y t) * nrm (Y (t+1)))) {j : ℕ} (h1 : 1 ≤ j) :
    nrm (Y j) = 0 := by
  have hM0 : 0 ≤ M := (nrm_nonneg _).trans (hM 1 le_rfl)
  set S : ℕ → ℝ := fun j => if Starts α j then nrm (Y (j+1)) ^ 2 else (nrm (Y j) - nrm (Y (j+1))) ^ 2 with hS
  have hS0 : ∀ j, 0 ≤ S j := fun j => by simp only [hS]; split_ifs <;> positivity
  have hsw := fun j => hL.isInf.exists_sw hL.pos hL.le_half (max j 1)
  have hb : ∀ n, ∑ j ∈ Finset.range n, S j ≤ M * M := fun n => by
    obtain ⟨t, h2, h3⟩ := hsw n
    have h4 := (gapSum_mono (α := α) Y ((le_max_left n 1).trans h2)).trans (h t ((le_max_right n 1).trans h2) h3)
    have h5 : nrm (Y t) * nrm (Y (t+1)) ≤ M * M :=
      mul_le_mul (hM t ((le_max_right n 1).trans h2)) (hM (t+1) (by omega)) (nrm_nonneg _) hM0
    have e : gapSum α n Y = 1/2 * ∑ j ∈ Finset.range n, S j := rfl
    change gapSum α n Y ≤ _ at h4
    rw [e] at h4
    linarith
  have hsum : Summable S := summable_of_sum_range_le hS0 hb
  have h0 : gapSum α j Y ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h2 : ∀ᶠ t in atTop, S t < (ε / (M + 1)) ^ 2 :=
      hsum.tendsto_atTop_zero.eventually (gt_mem_nhds (by positivity))
    obtain ⟨T, hT⟩ := eventually_atTop.1 h2
    obtain ⟨t, h3, h4⟩ := hsw (max T j)
    have h5 : 1 ≤ t := (le_max_right _ 1).trans h3
    have h6 : max T j ≤ t := (le_max_left _ 1).trans h3
    have h7 := hT t ((le_max_left T j).trans h6)
    have h8 : S t = nrm (Y (t+1)) ^ 2 := ite_eq_left (Or.inr h4)
    rw [h8] at h7
    have h9 : nrm (Y (t+1)) ≤ ε / (M + 1) := (lt_of_pow_lt_pow_left₀ 2 (by positivity) h7).le
    refine ((gapSum_mono (α := α) Y ((le_max_right T j).trans h6)).trans (h t h5 h4)).trans ?_
    have h10 : nrm (Y t) * nrm (Y (t+1)) ≤ M * (ε / (M + 1)) := mul_le_mul (hM t h5) h9 (nrm_nonneg _) hM0
    have h11 : M * (ε / (M + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have h2 := gapSum_ge (α := α) h1 le_rfl Y
  have h3 : nrm (Y j) ^ 2 ≤ 0 := h2.trans (by
    have : (0:ℝ) ≤ 2 * j := by positivity
    nlinarith [gapSum_nonneg (α := α) j Y])
  exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h3 (sq_nonneg _))

/-! ### Uniqueness of the potentials -/

/-- For Y = h_j(t) - h_j(s) one has Y² ≤ m_j (t - s) Y and |Y| ≤ 2 |t - s| (08_easyplane.tex:419-420). -/
theorem hP_pair (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) (t s : ℝ) :
    (hP α z j t - hP α z j s) ^ 2 ≤ mr α j * ((t - s) * (hP α z j t - hP α z j s)) ∧
      |hP α z j t - hP α z j s| ≤ 2 * |t - s| := by
  have h1 := phi_sub (wt_wt α j z) (const ℝ (t - lP0 α z j)) (const ℝ (s - lP0 α z j)) 0
  simp only [const_apply] at h1
  have h2 := mfl_nonneg (wt_wt α j z) (const ℝ (t - lP0 α z j)) (const ℝ (s - lP0 α z j)) 0
  have h3 := mfl_le (wt_wt α j z) (c := mr α j) (fun r => by
    have h4 := (qP_mem α z j (r + lP0 α z j)).2
    rw [qP_eq α z hj, add_sub_cancel_right] at h4
    exact h4.le) (const ℝ (t - lP0 α z j)) (const ℝ (s - lP0 α z j)) 0
  have h5 := mfl_le (wt_wt α j z) (fl_le_two (wt_wt α j z)) (const ℝ (t - lP0 α z j)) (const ℝ (s - lP0 α z j)) 0
  have e : hP α z j t - hP α z j s =
      mfl (wt_wt α j z) (const ℝ (t - lP0 α z j)) (const ℝ (s - lP0 α z j)) 0 * (t - s) := by
    rw [hP_eq α z hj, hP_eq α z hj, add_sub_add_left_eq_sub, h1]
    ring
  rw [e]
  set μ := mfl (wt_wt α j z) (const ℝ (t - lP0 α z j)) (const ℝ (s - lP0 α z j)) 0
  constructor
  · have : 0 ≤ μ * (t - s) ^ 2 := by positivity
    nlinarith
  · rw [abs_mul, abs_of_nonneg h2]
    exact mul_le_mul_of_nonneg_right h5 (abs_nonneg _)

theorem KP_sub_LL (hL : IsLen α N) {f g : ℕ → ℝ → ℝ} (hf : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → LL (f i))
    (hg : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → LL (g i)) {i : ℕ} (h1 : 1 ≤ i) (h2 : (i:ℕ∞) ≤ N) (x : ℝ) :
    KP α N (fun k y => f k y - g k y) i x = KP α N f i x - KP α N g i x := by
  have h3 := KP_add hL hf (fun i a b => (hg i a b).smul (-1)) h1 h2 x
  rw [KP_smul] at h3
  rw [KP_congr (h' := fun k y => f k y + -1 * g k y) (fun k _ _ y => by ring) h1 h2 x, h3]
  ring

section Unique
variable {c z : ℝ} {C : ℝ≥0} {l l' : ℕ → ℝ → ℝ}

/-- h_j(l_j) - h_j(l'_j) in the rows j ≥ 1. -/
def dh (α z : ℝ) (l l' : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ := if 1 ≤ j then hP α z j (l j x) - hP α z j (l' j x) else 0

theorem dh_of {j : ℕ} (hj : 1 ≤ j) (x : ℝ) : dh α z l l' j x = hP α z j (l j x) - hP α z j (l' j x) := ite_eq_left hj

theorem dh_mem (hl : ∀ j : ℕ, 1 ≤ j → MemLp (fun x => l j x - lP0 α z j) 2)
    (hl' : ∀ j : ℕ, 1 ≤ j → MemLp (fun x => l' j x - lP0 α z j) 2) (j : ℕ) : MemLp (dh α z l l' j) 2 := by
  by_cases hj : 1 ≤ j
  · have a1 := (hl j hj).sub (hl' j hj)
    have m : ∀ {f : ℝ → ℝ}, MemLp (fun x => f x - lP0 α z j) 2 →
        AEStronglyMeasurable (fun x => hP α z j (f x)) volume := fun h => by
      have h1 := (continuous_hP α z hj).comp_aestronglyMeasurable (h.aestronglyMeasurable.add_const (lP0 α z j))
      refine h1.congr (Eventually.of_forall fun x => ?_)
      change hP α z j (_ - _ + _) = _
      rw [sub_add_cancel]
    refine (a1.const_mul 2).of_le (((m (hl j hj)).sub (m (hl' j hj))).congr (Eventually.of_forall fun x => (dh_of hj x).symm))
      (Eventually.of_forall fun x => ?_)
    rw [dh_of hj, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (zero_lt_two' ℝ)]
    refine ((hP_pair α z hj _ _).2).trans (le_of_eq ?_)
    change _ = 2 * |l j x - lP0 α z j - (l' j x - lP0 α z j)|
    rw [sub_sub_sub_cancel_right]
  · have : dh α z l l' j = fun _ => 0 := funext fun x => ite_eq_right hj
    rw [this]; exact MemLp.zero'

theorem dh_eq (hL : IsLen α ⊤) (hl : ∀ j : ℕ, 1 ≤ j → MemLp (fun x => l j x - lP0 α z j) 2)
    (hl' : ∀ j : ℕ, 1 ≤ j → MemLp (fun x => l' j x - lP0 α z j) 2)
    (h : ∀ j : ℕ, 1 ≤ j → ∀ᵐ x, l j x = (if j = 1 then c * sP α x else 0) + KP α ⊤ (fun i y => hP α z i (l i y)) j x)
    (h' : ∀ j : ℕ, 1 ≤ j → ∀ᵐ x, l' j x = (if j = 1 then c * sP α x else 0) + KP α ⊤ (fun i y => hP α z i (l' i y)) j x)
    {j : ℕ} (hj : 1 ≤ j) : ∀ᵐ x, KP α ⊤ (dh α z l l') j x = l j x - l' j x := by
  filter_upwards [h j hj, h' j hj] with x h1 h2
  rw [KP_congr (fun i a b y => dh_of a y) hj le_top x, KP_sub_LL hL (fun i a _ => ll_hP z a (LL.of_two (hl i a)))
    (fun i a _ => ll_hP z a (LL.of_two (hl' i a))) hj le_top x, h1, h2]
  ring

/-- **The boundary estimate for two solutions** (08_easyplane.tex:419-421): for Y = h - h' the sum on the right of (4.26)
through a run end t is at most ½ ‖Y_t‖₂ ‖Y_{t+1}‖₂. -/
theorem dh_gap (hL : IsLen α ⊤) (hl : ∀ j : ℕ, 1 ≤ j → MemLp (fun x => l j x - lP0 α z j) 2)
    (hl' : ∀ j : ℕ, 1 ≤ j → MemLp (fun x => l' j x - lP0 α z j) 2)
    (h : ∀ j : ℕ, 1 ≤ j → ∀ᵐ x, l j x = (if j = 1 then c * sP α x else 0) + KP α ⊤ (fun i y => hP α z i (l i y)) j x)
    (h' : ∀ j : ℕ, 1 ≤ j → ∀ᵐ x, l' j x = (if j = 1 then c * sP α x else 0) + KP α ⊤ (fun i y => hP α z i (l' i y)) j x)
    {t : ℕ} (h1 : 1 ≤ t) (hs : (row α t).sw) :
    gapSum α t (cx (dh α z l l')) ≤ 1/2 * (nrm (cx (dh α z l l') t) * nrm (cx (dh α z l l') (t+1))) := by
  refine (prefix_gap hL (dh_mem hl hl') h1 (ENat.natCast_lt_top t) hs).trans ?_
  have : ∑ j ∈ Finset.range t, ∫ x, dh α z l l' (j+1) x * (dh α z l l' (j+1) x - KP α ⊤ (dh α z l l') (j+1) x) ≤ 0 := by
    refine Finset.sum_nonpos fun j _ => integral_nonpos_of_ae ?_
    filter_upwards [dh_eq hL hl hl' h h' (show 1 ≤ j+1 by omega)] with x hx
    have h2 := (hP_pair α z (show 1 ≤ j+1 by omega) (l (j+1) x) (l' (j+1) x)).1
    have hm : mr α (j+1) = 1 := ite_eq_right (hL.isInf (j+1) (by omega)).ne'
    rw [hm, one_mul, ← dh_of (by omega)] at h2
    rw [hx]
    change _ ≤ (0:ℝ)
    nlinarith
  linarith

/-- **Uniqueness of the potentials at an irrational angle in the class sup_j ‖l_j - l_j⁰‖₂ < ∞** (08_easyplane.tex:405-406,
419-424). -/
theorem unique_L2 (hL : IsLen α ⊤) (hl : ∀ j : ℕ, 1 ≤ j → MemLp (fun x => l j x - lP0 α z j) 2)
    (hl' : ∀ j : ℕ, 1 ≤ j → MemLp (fun x => l' j x - lP0 α z j) 2)
    (hC : ∀ j : ℕ, 1 ≤ j → eLpNorm (fun x => l j x - lP0 α z j) 2 volume ≤ C)
    (hC' : ∀ j : ℕ, 1 ≤ j → eLpNorm (fun x => l' j x - lP0 α z j) 2 volume ≤ C)
    (h : ∀ j : ℕ, 1 ≤ j → ∀ᵐ x, l j x = (if j = 1 then c * sP α x else 0) + KP α ⊤ (fun i y => hP α z i (l i y)) j x)
    (h' : ∀ j : ℕ, 1 ≤ j → ∀ᵐ x, l' j x = (if j = 1 then c * sP α x else 0) + KP α ⊤ (fun i y => hP α z i (l' i y)) j x)
    {j : ℕ} (hj : 1 ≤ j) : l j =ᵐ[volume] l' j := by
  have hm := dh_mem hl hl'
  have hmc : ∀ j, MemLp (cx (dh α z l l') j) 2 := fun j => (hm j).ofReal
  have hb : ∀ j, 1 ≤ j → nrm (cx (dh α z l l') j) ≤ (2 * (C + C) : ℝ≥0) := fun j hj => by
    rw [nrm_eq (hmc j)]
    refine ENNReal.toReal_le_coe_of_le_coe ?_
    have h1 : eLpNorm (cx (dh α z l l') j) 2 volume ≤
        (2:ℝ≥0) • eLpNorm ((fun x => l j x - lP0 α z j) - fun x => l' j x - lP0 α z j) 2 volume := by
      refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (hmc j).aestronglyMeasurable (Eventually.of_forall fun x => ?_) 2
      have h2 := (hP_pair α z hj (l j x) (l' j x)).2
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm]
      change ‖((dh α z l l' j x : ℝ) : ℂ)‖ ≤ (2:ℝ) * ‖l j x - lP0 α z j - (l' j x - lP0 α z j)‖
      rw [Complex.norm_real, dh_of hj, sub_sub_sub_cancel_right]
      exact h2
    refine h1.trans ?_
    rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, ENNReal.coe_add]
    exact mul_le_mul_right ((eLpNorm_sub_le one_le_two).trans (add_le_add (hC j hj) (hC' j hj))) _
  have h0 : ∀ j, 1 ≤ j → dh α z l l' j =ᵐ[volume] 0 := fun j hj => by
    have h1 := vanish hL hb (fun t h2 h3 => dh_gap hL hl hl' h h' h2 h3) hj
    have h2 := nrm_cx_sq (dh α z l l') j
    rw [h1, zero_pow two_ne_zero] at h2
    have h3 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) (hm j).integrable_sq).1 h2.symm
    filter_upwards [h3] with x hx
    exact pow_eq_zero_iff two_ne_zero |>.1 hx
  have hmono : StrictMono (hP α z j) := strictMono_of_hasDerivAt_pos (hasDerivAt_hP α z hj) fun s => (qP_mem α z j s).1
  filter_upwards [h0 j hj] with x hx
  rw [dh_of hj] at hx
  exact hmono.injective (sub_eq_zero.1 hx)

end Unique

/-- **The solution at an irrational angle in the class of the text** (08_easyplane.tex:405-406): the potentials l_j satisfy
sup_j (‖l_j - l_j⁰‖_∞ + ‖l_j - l_j⁰‖₂) ≤ 8π sin(πα) |b| max(1, 1/(2πα)), and they are the only solution almost everywhere with
sup_j ‖l_j - l_j⁰‖₂ < ∞. -/
theorem irrational_class (hL : IsLen α ⊤) (b z : ℝ) :
    (∀ j x, |lE α b z j x - lP0 α z j| ≤ 4 * π * Real.sin (π * α) * |b| * bdC α) ∧
      (∀ j, eLpNorm (fun x => lE α b z j x - lP0 α z j) 2 volume ≤
        ENNReal.ofReal (4 * π * Real.sin (π * α) * |b| * bdC α)) ∧
      ∀ (C : ℝ≥0) (l : ℕ → ℝ → ℝ), (∀ j : ℕ, 1 ≤ j → eLpNorm (fun x => l j x - lP0 α z j) 2 volume ≤ C) →
        (∀ j : ℕ, 1 ≤ j → ∀ᵐ x, l j x = (if j = 1 then 4 * π * b * Real.sin (π * α) * sP α x else 0) +
          KP α ⊤ (fun i y => hP α z i (l i y)) j x) → ∀ j, 1 ≤ j → l j =ᵐ[volume] lE α b z j := by
  have e : ∀ j, (fun x => lE α b z j x - lP0 α z j) = (dev α b z j).fn := fun j => funext fun x => by
    rw [lE_apply, add_sub_cancel_left]
  have h2 : ∀ j, eLpNorm (fun x => lE α b z j x - lP0 α z j) 2 volume ≤
      ENNReal.ofReal (4 * π * Real.sin (π * α) * |b| * bdC α) := fun j => by
    rw [e]
    exact ((dev α b z j).eLpNorm_le one_le_two).trans (ENNReal.ofReal_le_ofReal (dev_norm hL.pos hL.le_half b z j))
  refine ⟨fun j x => ?_, h2, fun C l hC h j hj => ?_⟩
  · rw [lE_apply, add_sub_cancel_left]
    exact ((dev α b z j).abs_le_norm x).trans (dev_norm hL.pos hL.le_half b z j)
  · refine unique_L2 hL (c := ampl α b) (C := max C (4 * π * Real.sin (π * α) * |b| * bdC α).toNNReal) (z := z)
      (fun j hj => (hC j hj).trans_lt ENNReal.coe_lt_top) (fun j _ => (h2 j).trans_lt ENNReal.ofReal_lt_top)
      (fun j hj => (hC j hj).trans (ENNReal.coe_le_coe.2 (le_max_left _ _)))
      (fun j _ => (h2 j).trans (ENNReal.coe_le_coe.2 (le_max_right _ _))) h
      (fun j hj => Eventually.of_forall fun x => lE_nl hL b z hj le_top x) hj

#print axioms prefix_gap
#print axioms vanish
#print axioms dh_gap
#print axioms unique_L2
#print axioms irrational_class
end XXZ.AnnalsGibbs.TBA.Plane
end
