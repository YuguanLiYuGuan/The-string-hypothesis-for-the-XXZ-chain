import AnnalsGibbs.ClaudeTBADecay
import AnnalsGibbs.ClaudeTBAPlaneUniq

/-!
Infinite tables.  Two approximate solutions of the linear or of the nonlinear equation in the
rows 1, …, t are close to each other on a fixed row j if t is large, whatever the functions in
row t+1 are.  This gives uniqueness in the class sup_j ‖l_j - l_j⁰‖_∞ < ∞.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane

variable {α : ℝ}

theorem sP_mass_le (c : ℝ) (f : ℝ →ᵇ ℝ) : ‖cvB (sM c) f‖ ≤ 1/2 * ‖f‖ :=
  ((cvB (sM c)).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right ((cvB_norm _).trans (sM_mass c)) (norm_nonneg _))

/-- In the rows 1, …, t of an infinite table 𝒦 is the truncated operator plus the term from
row t+1. -/
theorem KB_top {t : ℕ} (h : Adm α t) {B : ℕ → ℝ →ᵇ ℝ} (hB : B 0 = 0) {j : ℕ} (h1 : 1 ≤ j)
    (h2 : j ≤ t) : KB α ⊤ B j = (tableSys h).K repB B j +
      if j = t then cvB (sM (row α (t+1)).c) (B (t+1)) else 0 := by
  rw [KB_eq h le_top hB h1 h2]
  congr 1
  by_cases h3 : j = t
  · rw [ite_eq_left ⟨h3, by simp⟩, ite_eq_left h3]
  · rw [ite_eq_right (fun h => h3 h.1), ite_eq_right h3]

theorem norm_mul_le_of_unit {q : ℝ →ᵇ ℝ} (h0 : ∀ x, 0 ≤ q x) (h1 : ∀ x, q x ≤ 1) (f : ℝ →ᵇ ℝ) :
    ‖q * f‖ ≤ ‖f‖ := by
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x => ?_
  change ‖q x * f x‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg (h0 x)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h1 x)).trans (f.norm_coe_le_norm x)

/-- The linear equation in the rows 1, …, t of an infinite table. -/
theorem Inf.lin_window (hi : Inf α) (h0 : 0 < α) (h2 : α ≤ 1/2) {j : ℕ} (hj : 1 ≤ j) {ε : ℝ}
    (hε : 0 < ε) : ∃ t₀, j ≤ t₀ ∧ ∀ t, t₀ ≤ t → ∀ (q X g : ℕ → ℝ →ᵇ ℝ) (a B : ℝ),
      (∀ i x, 0 ≤ q i x) → (∀ i x, q i x ≤ 1) → X 0 = 0 →
      (∀ i, 1 ≤ i → i ≤ t → X i = g i + q i * KB α ⊤ X i) →
      (∀ i, 1 ≤ i → i ≤ t → ‖g i‖ ≤ a) → ‖X (t+1)‖ ≤ B →
      ∀ i, i ≤ j → ‖X i‖ ≤ j * (2 * t * a) + ε * B := by
  obtain ⟨t₀, h3, h4⟩ := hi.compare h0 h2 hj hε
  refine ⟨t₀, h3, fun t ht q X g a B hq0 hq1 hX0 hX hg hB => ?_⟩
  have hA := hi.adm h0 h2 (show 1 ≤ t by omega)
  have ha : 0 ≤ a := (norm_nonneg _).trans (hg 1 le_rfl (by omega))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hq : (tableSys hA).Fill q := ⟨hq0, fun j _ => hq1 j, fun j x => (hq1 j x).trans (by norm_num)⟩
  refine h4 t ht hA q hq X g (q t * cvB (sM (row α (t+1)).c) (X (t+1))) a B ha hB0 hX0
    (fun i h5 h6 => ?_) hg ?_
  · nth_rewrite 1 [hX i h5 h6]
    rw [KB_top hA hX0 h5 h6, mul_add, add_assoc]
    congr 1
    rw [add_comm]
    congr 1
    by_cases h7 : i = t
    · subst h7; rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right h7, ite_eq_right h7, mul_zero]
  · refine (norm_mul_le_of_unit (hq0 t) (hq1 t) _).trans ((sP_mass_le _ _).trans ?_)
    linarith

theorem Inf.wt₂_zero (hi : Inf α) (h2 : α ≤ 1/2) (j : ℕ) (z : ℝ) : wt₂ α j z = 0 := by
  refine ite_eq_right (ne_of_gt ?_)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact row_zero_d h2
  · exact hi j hj

/-- The nonlinear equation in the rows 1, …, t, with errors in both equations. -/
theorem Inf.nl_window (hi : Inf α) (h0 : 0 < α) (h2 : α ≤ 1/2) {j : ℕ} (hj : 1 ≤ j) {ε : ℝ}
    (hε : 0 < ε) : ∃ t₀, j ≤ t₀ ∧ ∀ t, t₀ ≤ t → ∀ (z : ℝ)
      (w w' Y Y' r r' : ℕ → ℝ →ᵇ ℝ) (a B : ℝ), Y 0 = 0 → Y' 0 = 0 →
      (∀ i, 1 ≤ i → i ≤ t → ∀ x, Y i x = phi (wt₁ α i z) (wt₂ α i z) (w i x) + r i x) →
      (∀ i, 1 ≤ i → i ≤ t → ∀ x, Y' i x = phi (wt₁ α i z) (wt₂ α i z) (w' i x) + r' i x) →
      (∀ i, 1 ≤ i → i ≤ t → ‖(w i - KB α ⊤ Y i) - (w' i - KB α ⊤ Y' i)‖ ≤ a) →
      (∀ i, 1 ≤ i → i ≤ t → ‖r i - r' i‖ ≤ a) → ‖Y (t+1)‖ ≤ B → ‖Y' (t+1)‖ ≤ B →
      ∀ i, i ≤ j → ‖Y i - Y' i‖ ≤ j * (2 * t * (2 * a)) + ε * B := by
  obtain ⟨t₀, h3, h4⟩ := hi.lin_window h0 h2 hj (half_pos hε)
  refine ⟨t₀, h3, fun t ht z w w' Y Y' r r' a B hY0 hY0' hY hY' hw hr hB hB' => ?_⟩
  set q : ℕ → ℝ →ᵇ ℝ := fun i => mfl (wt_wt α i z) (w i) (w' i) with hqd
  have hq0 : ∀ i x, 0 ≤ q i x := fun i x => mfl_nonneg _ _ _ x
  have hq1 : ∀ i x, q i x ≤ 1 := fun i x =>
    mfl_le _ (fl_le_one (wt_wt α i z) (hi.wt₂_zero h2 i z)) _ _ x
  have hX : ∀ i, 1 ≤ i → i ≤ t → Y i - Y' i =
      (q i * ((w i - KB α ⊤ Y i) - (w' i - KB α ⊤ Y' i)) + (r i - r' i)) +
        q i * KB α ⊤ (fun i => Y i - Y' i) i := by
    intro i h5 h6
    rw [KB_sub]
    refine BoundedContinuousFunction.ext fun x => ?_
    have h7 : phi (wt₁ α i z) (wt₂ α i z) (w i x) - phi (wt₁ α i z) (wt₂ α i z) (w' i x) =
        q i x * (w i x - w' i x) := phi_sub (wt_wt α i z) (w i) (w' i) x
    change Y i x - Y' i x = (q i x * ((w i x - KB α ⊤ Y i x) - (w' i x - KB α ⊤ Y' i x)) +
      (r i x - r' i x)) + q i x * (KB α ⊤ Y i x - KB α ⊤ Y' i x)
    rw [hY i h5 h6 x, hY' i h5 h6 x]
    linear_combination h7
  have h5 := h4 t ht q (fun i => Y i - Y' i)
    (fun i => q i * ((w i - KB α ⊤ Y i) - (w' i - KB α ⊤ Y' i)) + (r i - r' i)) (2*a) (2*B)
    hq0 hq1 (by rw [hY0, hY0', sub_zero]) hX (fun i h5 h6 => by
      refine (norm_add_le _ _).trans ?_
      have h7 := (norm_mul_le_of_unit (hq0 i) (hq1 i) _).trans (hw i h5 h6)
      have h8 := hr i h5 h6
      linarith) ((norm_sub_le _ _).trans (by linarith))
  intro i hij
  refine (h5 i hij).trans (le_of_eq ?_)
  ring

/-- Uniqueness of the nonlinear equation in the class of bounded deviations. -/
theorem Inf.nl_unique (hi : Inf α) (h0 : 0 < α) (h2 : α ≤ 1/2) {z B : ℝ}
    {w w' Y Y' p : ℕ → ℝ →ᵇ ℝ} (hY0 : Y 0 = 0) (hY0' : Y' 0 = 0)
    (hY : ∀ i, 1 ≤ i → ∀ x, Y i x = phi (wt₁ α i z) (wt₂ α i z) (w i x))
    (hY' : ∀ i, 1 ≤ i → ∀ x, Y' i x = phi (wt₁ α i z) (wt₂ α i z) (w' i x))
    (hw : ∀ i, 1 ≤ i → w i = KB α ⊤ Y i + p i) (hw' : ∀ i, 1 ≤ i → w' i = KB α ⊤ Y' i + p i)
    (hB : ∀ i, 1 ≤ i → ‖Y i‖ ≤ B) (hB' : ∀ i, 1 ≤ i → ‖Y' i‖ ≤ B) (j : ℕ) : Y j = Y' j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [hY0, hY0']
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1 le_rfl)
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨t, h3, h4⟩ := hi.nl_window h0 h2 hj (ε := ε / (B + 1)) (by positivity)
  have h5 := h4 t le_rfl z w w' Y Y' 0 0 0 B hY0 hY0'
    (fun i h5 _ x => by rw [hY i h5 x]; exact (add_zero _).symm)
    (fun i h5 _ x => by rw [hY' i h5 x]; exact (add_zero _).symm)
    (fun i h5 h6 => by rw [hw i h5, hw' i h5, add_sub_cancel_left, add_sub_cancel_left, sub_self,
      norm_zero])
    (fun i h5 h6 => by simp) (hB _ (by omega)) (hB' _ (by omega)) j le_rfl
  rw [mul_zero, mul_zero, mul_zero, zero_add] at h5
  rw [zero_add]
  refine h5.trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- Uniqueness of the linear equation in the class of uniformly bounded densities. -/
theorem Inf.lin_unique (hi : Inf α) (h0 : 0 < α) (h2 : α ≤ 1/2) {B : ℝ}
    {q X X' g : ℕ → ℝ →ᵇ ℝ} (hq0 : ∀ i x, 0 ≤ q i x) (hq1 : ∀ i x, q i x ≤ 1) (hX0 : X 0 = 0)
    (hX0' : X' 0 = 0) (hX : ∀ i, 1 ≤ i → X i = g i + q i * KB α ⊤ X i)
    (hX' : ∀ i, 1 ≤ i → X' i = g i + q i * KB α ⊤ X' i)
    (hB : ∀ i, 1 ≤ i → ‖X i‖ ≤ B) (hB' : ∀ i, 1 ≤ i → ‖X' i‖ ≤ B) (j : ℕ) : X j = X' j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [hX0, hX0']
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1 le_rfl)
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨t, h3, h4⟩ := hi.lin_window h0 h2 hj (ε := ε / (2 * B + 1)) (by positivity)
  have h5 := h4 t le_rfl q (fun i => X i - X' i) 0 0 (2*B) hq0 hq1 (by rw [hX0, hX0', sub_zero])
    (fun i h5 _ => by
      rw [KB_sub, mul_sub]
      nth_rewrite 1 [hX i h5, hX' i h5]
      change _ = 0 + _
      abel)
    (fun i _ _ => by simp) ((norm_sub_le _ _).trans (by
      have a1 := hB (t+1) (by omega)
      have a2 := hB' (t+1) (by omega)
      linarith)) j le_rfl
  rw [mul_zero, mul_zero, zero_add] at h5
  rw [zero_add]
  refine h5.trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

#print axioms Inf.nl_unique
#print axioms Inf.lin_unique
end XXZ.AnnalsGibbs.TBA.Plane
end
