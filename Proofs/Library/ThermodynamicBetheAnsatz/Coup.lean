import AnnalsGibbs.ClaudeTBABrec

/-!
The coupled equations on truncations.  Testing the nearest-neighbour equations with the columns
y ↦ B_ji(x - y) gives identities with a single boundary term, for integrable H and for bounded
continuous φ.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane
open Species

/-! ### Reflection -/

theorem conv_refl {k : ℝ → ℝ} (hk : ∀ u, k (-u) = k u) (f : ℝ → ℝ) (x y : ℝ) :
    conv k (fun w => f (x - w)) y = conv k f (x - y) := by
  unfold conv
  rw [← integral_sub_left_eq_self (fun w => k (x - y - w) * f w) volume x]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  change k (y - w) * f (x - w) = k (x - y - (x - w)) * f (x - w)
  rw [← hk]; congr 2; ring

theorem KP_refl (α : ℝ) (N : ℕ∞) (f : ℕ → ℝ → ℝ) (j : ℕ) (x y : ℝ) :
    KP α N (fun i w => f i (x - w)) j y = KP α N f j (x - y) := by
  unfold KP
  rw [conv_refl (sP_neg _), conv_refl (sP_neg _), conv_refl (dP_neg _ _)]

theorem conv_swap (k f : ℝ → ℝ) (x : ℝ) : ∫ y, f y * k (x - y) = conv k f x :=
  integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)

theorem conv_left_mul (c : ℝ) (k f : ℝ → ℝ) (x : ℝ) :
    conv (fun u => c * k u) f x = c * conv k f x := by
  unfold conv
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)

theorem conv_zero_left (f : ℝ → ℝ) (x : ℝ) : conv (fun _ => 0) f x = 0 := by unfold conv; simp

/-! ### The columns of 𝒦 -/

variable {α : ℝ} {N : ℕ∞}

/-- The three possible entries of a column are at different places. -/
theorem conv_Ker (i j : ℕ) (hi : 1 ≤ i) (hi2 : (i:ℕ∞) ≤ N) (f : ℝ → ℝ) (x : ℝ) :
    conv (Ker α N j i) f x =
      (if j = i + 1 then (row α (i+1)).σ * (row α i).σ * conv (sP (row α (i+1)).c) f x else 0) +
      (if j + 1 = i then conv (sP (row α i).c) f x else 0) +
      (if j = i then (if (row α i).sw then conv (dP (row α i).c (row α i).d) f x else 0) else 0) := by
  by_cases h1 : j = i + 1
  · subst h1
    have e : Ker α N (i+1) i = fun x => (row α (i+1)).σ * (row α i).σ * sP (row α (i+1)).c x := by
      funext x
      unfold Ker
      rw [ite_eq_left (show 2 ≤ i + 1 by omega), Nat.add_sub_cancel, ite_eq_left rfl,
        ite_eq_right (show ¬ i + 1 + 1 = i by omega), ite_eq_right (show ¬ i + 1 = i by omega)]
      simp only [ite_self, add_zero]
    rw [e, conv_left_mul, ite_eq_left rfl, ite_eq_right (show ¬ i + 1 + 1 = i by omega),
      ite_eq_right (show ¬ i + 1 = i by omega), add_zero, add_zero]
  by_cases h2 : j + 1 = i
  · subst h2
    have h3 : (j:ℕ∞) < N := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self j) hi2
    have e : Ker α N j (j+1) = sP (row α (j+1)).c := by
      funext x
      unfold Ker
      rw [ite_eq_right (show ¬ j - 1 = j + 1 by omega), ite_eq_left h3, ite_eq_left rfl,
        ite_eq_right (show ¬ j = j + 1 by omega)]
      simp only [mul_zero, ite_self, add_zero, zero_add]
    rw [e, ite_eq_right h1, ite_eq_left rfl, ite_eq_right (show ¬ j = j + 1 by omega), zero_add,
      add_zero]
  by_cases h3 : j = i
  · subst h3
    have e : Ker α N j j = fun x => if (row α j).sw then dP (row α j).c (row α j).d x else 0 := by
      funext x
      unfold Ker
      rw [ite_eq_right (show ¬ j - 1 = j by omega), ite_eq_right (show ¬ j + 1 = j by omega),
        ite_eq_left rfl]
      simp only [mul_zero, ite_self, zero_add]
    rw [e, ite_eq_right h1, ite_eq_right h2, ite_eq_left rfl, zero_add, zero_add]
    by_cases h4 : (row α j).sw
    · simp only [ite_eq_left h4]
    · simp only [ite_eq_right h4]; exact conv_zero_left f x
  · have e : Ker α N j i = fun _ => 0 := by
      funext x
      unfold Ker
      rw [ite_eq_right h2, ite_eq_right h3]
      have h4 : (if 2 ≤ j then (row α j).σ * (row α (j-1)).σ *
          (if j-1 = i then sP (row α j).c x else 0) else 0) = 0 := by
        split_ifs with h5 h6
        · omega
        · exact mul_zero _
        · rfl
      rw [h4]; simp only [ite_self, add_zero]
    rw [e, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, conv_zero_left, add_zero, add_zero]

/-- Σ_j 𝒦_ji * f_j = (𝒦ᵀ f)_i, as soon as the truncation contains the neighbours of i. -/
theorem sum_Ker (f : ℕ → ℝ → ℝ) {i t : ℕ} (hi : 1 ≤ i) (hi2 : (i:ℕ∞) ≤ N)
    (ht : ((t+1:ℕ):ℕ∞) ≤ N) (hit : i ≤ t ∨ ((t+1:ℕ):ℕ∞) = N) (x : ℝ) :
    ∑ j ∈ Finset.range (t+1), conv (Ker α N (j+1) i) (f (j+1)) x = KPt α N f i x := by
  have hit' : i ≤ t + 1 := by
    rcases hit with h | h
    · omega
    · rw [← h] at hi2; exact_mod_cast hi2
  simp only [conv_Ker (α := α) (N := N) i _ hi hi2, Finset.sum_add_distrib]
  rw [KPt_eq]
  have e1 : ∑ j ∈ Finset.range (t+1), (if j + 1 = i + 1 then (row α (i+1)).σ * (row α i).σ *
      conv (sP (row α (i+1)).c) (f (j+1)) x else 0) =
      if (i:ℕ∞) < N then (row α (i+1)).σ * (row α i).σ * conv (sP (row α (i+1)).c) (f (i+1)) x else 0 := by
    have h1 : ∀ j ∈ Finset.range (t+1), (if j + 1 = i + 1 then (row α (i+1)).σ * (row α i).σ *
        conv (sP (row α (i+1)).c) (f (j+1)) x else 0) = if j = i then (row α (i+1)).σ * (row α i).σ *
        conv (sP (row α (i+1)).c) (f (i+1)) x else 0 := fun j _ => by
      by_cases h : j = i
      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right h, ite_eq_right (by omega)]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
    by_cases h2 : i ≤ t
    · rw [ite_eq_left (Finset.mem_range.2 (Nat.lt_succ_of_le h2)), ite_eq_left]
      exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_of_le h2) ht
    · have h3 := hit.resolve_left h2
      have h4 : i = t + 1 := by omega
      rw [ite_eq_right (by simp; omega), ite_eq_right]
      rw [h4, h3]; exact lt_irrefl _
  have e2 : ∑ j ∈ Finset.range (t+1), (if j + 1 + 1 = i then conv (sP (row α i).c) (f (j+1)) x else 0) =
      if 2 ≤ i then 1 * conv (sP (row α i).c) (f (i-1)) x else 0 := by
    by_cases h2 : 2 ≤ i
    · have h1 : ∀ j ∈ Finset.range (t+1), (if j + 1 + 1 = i then conv (sP (row α i).c) (f (j+1)) x
          else 0) = if j = i - 2 then conv (sP (row α i).c) (f (i-1)) x else 0 := fun j _ => by
        by_cases h : j = i - 2
        · rw [ite_eq_left h, ite_eq_left (by omega), show j + 1 = i - 1 by omega]
        · rw [ite_eq_right h, ite_eq_right (by omega)]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega)),
        ite_eq_left h2, one_mul]
    · rw [ite_eq_right h2]
      exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
  have e3 : ∑ j ∈ Finset.range (t+1), (if j + 1 = i then (if (row α i).sw then
      conv (dP (row α i).c (row α i).d) (f (j+1)) x else 0) else 0) =
      if (row α i).sw then 1 * conv (dP (row α i).c (row α i).d) (f i) x else 0 := by
    have h1 : ∀ j ∈ Finset.range (t+1), (if j + 1 = i then (if (row α i).sw then
        conv (dP (row α i).c (row α i).d) (f (j+1)) x else 0) else 0) = if j = i - 1 then
          (if (row α i).sw then conv (dP (row α i).c (row α i).d) (f i) x else 0) else 0 := fun j _ => by
      by_cases h : j = i - 1
      · rw [ite_eq_left h, ite_eq_left (by omega), show j + 1 = i by omega]
      · rw [ite_eq_right h, ite_eq_right (by omega)]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega)), one_mul]
  rw [e1, e2, e3]
  ring

/-! ### The columns of B as test functions -/

/-- y ↦ B_ji(x - y), and zero outside the table. -/
def col (α : ℝ) (N : ℕ∞) (i : ℕ) (x : ℝ) (j : ℕ) : ℝ →ᵇ ℝ :=
  if h : CI (BR α j i) then (h.toB).compContinuous ⟨fun y => x - y, by fun_prop⟩ else 0

theorem col_apply (hL : IsLen α N) {i j : ℕ} (hi : 1 ≤ i) (hi2 : (i:ℕ∞) ≤ N) (h1 : 1 ≤ j)
    (h2 : (j:ℕ∞) ≤ N) (x y : ℝ) : col α N i x j y = BR α j i (x - y) := by
  unfold col
  rw [dite_eq_left (ci_BR hL h1 h2 hi hi2)]
  rfl

theorem int_refl {f : ℝ → ℝ} (hf : Integrable f) (x : ℝ) : Integrable fun y => f (x - y) :=
  hf.comp_sub_left x

section Truncated
variable (hL : IsLen α N) {i : ℕ} (hi : 1 ≤ i) (hi2 : (i:ℕ∞) ≤ N)
include hL hi hi2

/-- 𝒦 applied to the columns. -/
theorem KP_col {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (x y : ℝ) :
    KP α N (fun l => col α N i x l) j y =
      BR α j i (x - y) - (row α i).σ * Ker α N j i (x - y) := by
  rw [KP_congr (h := fun l => col α N i x l) (h' := fun l w => BR α l i (x - w))
    (fun l a b w => col_apply hL hi hi2 a b x w) h1 h2 y, KP_refl α N (fun l => BR α l i) j x y,
    B_rec hL hi hi2 h1 h2 (x - y)]
  ring

/-- The density identity on a truncation. -/
theorem green_D {H : ℕ → ℝ → ℝ} (hH : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → Integrable (H j)) {t : ℕ}
    (ht : ((t+1:ℕ):ℕ∞) ≤ N) (hit : i ≤ t ∨ ((t+1:ℕ):ℕ∞) = N) (x : ℝ) :
    ∑ j ∈ Finset.range (t+1), conv (BR α (j+1) i) (fun y => KPt α N H (j+1) y - H (j+1) y) x =
      -((row α i).σ * KPt α N H i x) -
        if ((t+1:ℕ):ℕ∞) < N then bdy α H (col α N i x) (t+1+1) else 0 := by
  have h1 := green hL hH (col α N i x) t ht
  have h2 : ∀ j ∈ Finset.range (t+1), ((∫ y, KPt α N H (j+1) y * col α N i x (j+1) y) -
      ∫ y, H (j+1) y * KP α N (fun l => col α N i x l) (j+1) y) =
      conv (BR α (j+1) i) (fun y => KPt α N H (j+1) y - H (j+1) y) x +
        (row α i).σ * conv (Ker α N (j+1) i) (H (j+1)) x := by
    intro j hj
    have hj' : ((j+1:ℕ):ℕ∞) ≤ N :=
      le_trans (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hj)) ht
    have cB := ci_BR hL (show 1 ≤ j+1 by omega) hj' hi hi2
    have cK := ci_Ker hL i (show 1 ≤ j+1 by omega) hj'
    have iH := hH (j+1) (by omega) hj'
    have iT := KPt_int hL hH (show 1 ≤ j+1 by omega) hj'
    have bmr : ∀ {f : ℝ → ℝ}, CI f → BM fun y => f (x - y) := fun {f} hf => by
      obtain ⟨C, hC⟩ := hf.bdd
      exact ⟨(hf.cont.comp (by fun_prop : Continuous fun y => x - y)).measurable, C, fun y => hC _⟩
    have a1 := mul_bdd_int iT (bmr cB)
    have a2 := mul_bdd_int iH (bmr cB)
    have a3 := mul_bdd_int iH (bmr cK)
    simp only [KP_col hL hi hi2 (show 1 ≤ j+1 by omega) hj', col_apply hL hi hi2 (show 1 ≤ j+1 by omega) hj']
    have e1 : ∫ y, H (j+1) y * (BR α (j+1) i (x - y) - (row α i).σ * Ker α N (j+1) i (x - y)) =
        (∫ y, H (j+1) y * BR α (j+1) i (x - y)) - (row α i).σ * ∫ y, H (j+1) y * Ker α N (j+1) i (x - y) := by
      rw [← integral_const_mul, ← integral_sub a2 (a3.const_mul _)]
      exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)
    have e2 : conv (BR α (j+1) i) (fun y => KPt α N H (j+1) y - H (j+1) y) x =
        (∫ y, KPt α N H (j+1) y * BR α (j+1) i (x - y)) - ∫ y, H (j+1) y * BR α (j+1) i (x - y) := by
      rw [← integral_sub a1 a2]
      unfold conv
      exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)
    rw [e1, e2, conv_swap (Ker α N (j+1) i)]
    ring
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_Ker H hi hi2 ht hit x] at h1
  linarith

/-- The identity for the potentials on a truncation. -/
theorem green_L (φ : ℕ → ℝ →ᵇ ℝ) {t : ℕ} (ht : ((t+1:ℕ):ℕ∞) ≤ N)
    (hit : i ≤ t ∨ ((t+1:ℕ):ℕ∞) = N) (x : ℝ) :
    ∑ j ∈ Finset.range (t+1), (row α (j+1)).σ *
      conv (BR α (j+1) i) (fun y => φ (j+1) y - KP α N (fun l => φ l) (j+1) y) x =
      KP α N (fun l => φ l) i x -
        if ((t+1:ℕ):ℕ∞) < N then
          bdy α (fun j y => (row α j).σ * BR α j i (x - y)) φ (t+1+1) else 0 := by
  have hψ : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → Integrable fun y => (row α j).σ * BR α j i (x - y) :=
    fun j a b => (int_refl (ci_BR hL a b hi hi2).int x).const_mul _
  have h1 := green hL hψ φ t ht
  have h2 : ∀ j ∈ Finset.range (t+1),
      ((∫ y, KPt α N (fun j y => (row α j).σ * BR α j i (x - y)) (j+1) y * φ (j+1) y) -
      ∫ y, (row α (j+1)).σ * BR α (j+1) i (x - y) * KP α N (fun l => φ l) (j+1) y) =
      (row α (j+1)).σ * conv (BR α (j+1) i) (fun y => φ (j+1) y - KP α N (fun l => φ l) (j+1) y) x -
        (row α i).σ * conv (Ker α N (j+1) i) (fun y => (row α (j+1)).σ * φ (j+1) y) x := by
    intro j hj
    have hj' : ((j+1:ℕ):ℕ∞) ≤ N :=
      le_trans (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hj)) ht
    have cB := ci_BR hL (show 1 ≤ j+1 by omega) hj' hi hi2
    have cK := ci_Ker hL i (show 1 ≤ j+1 by omega) hj'
    have iB := int_refl cB.int x
    have iK := int_refl cK.int x
    have bφ : BM (φ (j+1)) := ⟨(map_continuous _).measurable, ‖φ (j+1)‖, (φ (j+1)).norm_coe_le_norm⟩
    have bK : BM (KP α N (fun l => φ l) (j+1)) := by
      have : KP α N (fun l => φ l) (j+1) = KB α N φ (j+1) :=
        funext fun y => KP_KB hL (show 1 ≤ j+1 by omega) hj' φ y
      rw [this]
      exact ⟨(map_continuous _).measurable, ‖KB α N φ (j+1)‖, (KB α N φ (j+1)).norm_coe_le_norm⟩
    have a1 := mul_bdd_int iB bφ
    have a2 := mul_bdd_int iB bK
    have a3 := mul_bdd_int iK bφ
    have hσ := sg_sq α (j+1)
    have e0 : ∀ y, KPt α N (fun j y => (row α j).σ * BR α j i (x - y)) (j+1) y =
        (row α (j+1)).σ * (BR α (j+1) i (x - y) - (row α i).σ * Ker α N (j+1) i (x - y)) := by
      intro y
      unfold KPt
      congr 1
      rw [← KP_col hL hi hi2 (show 1 ≤ j+1 by omega) hj' x y]
      refine KP_congr (fun l a b w => ?_) (by omega) hj' y
      rw [col_apply hL hi hi2 a b, ← mul_assoc, sg_sq, one_mul]
    have e1 : ∫ y, KPt α N (fun j y => (row α j).σ * BR α j i (x - y)) (j+1) y * φ (j+1) y =
        (row α (j+1)).σ * (∫ y, BR α (j+1) i (x - y) * φ (j+1) y) -
          (row α (j+1)).σ * (row α i).σ * ∫ y, Ker α N (j+1) i (x - y) * φ (j+1) y := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (a1.const_mul _) (a3.const_mul _)]
      exact integral_congr_ae (Eventually.of_forall fun y => by simp only [e0]; ring)
    have e2 : ∫ y, (row α (j+1)).σ * BR α (j+1) i (x - y) * KP α N (fun l => φ l) (j+1) y =
        (row α (j+1)).σ * ∫ y, BR α (j+1) i (x - y) * KP α N (fun l => φ l) (j+1) y := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)
    have e3 : conv (BR α (j+1) i) (fun y => φ (j+1) y - KP α N (fun l => φ l) (j+1) y) x =
        (∫ y, BR α (j+1) i (x - y) * φ (j+1) y) -
          ∫ y, BR α (j+1) i (x - y) * KP α N (fun l => φ l) (j+1) y := by
      rw [← integral_sub a1 a2]
      unfold conv
      exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)
    have e4 : conv (Ker α N (j+1) i) (fun y => (row α (j+1)).σ * φ (j+1) y) x =
        (row α (j+1)).σ * ∫ y, Ker α N (j+1) i (x - y) * φ (j+1) y := by
      rw [conv_mul_left]; rfl
    rw [e1, e2, e3, e4]; ring
  rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
  have h3 := sum_Ker (α := α) (fun j y => (row α j).σ * φ j y) hi hi2 ht hit x
  have h4 : (row α i).σ * KPt α N (fun j y => (row α j).σ * φ j y) i x = KP α N (fun l => φ l) i x := by
    unfold KPt
    rw [← mul_assoc, sg_sq, one_mul]
    refine KP_congr (fun l a b w => ?_) hi hi2 x
    rw [← mul_assoc, sg_sq, one_mul]
  rw [h3, h4] at h1
  linarith

end Truncated

#print axioms sum_Ker
#print axioms green_D
#print axioms green_L
end XXZ.AnnalsGibbs.TBA.Plane
end
