import XXZ.PhaseThreeWedgeBound

/-! Step 61, fixed angle, §5. Count eigenlines with nonzero projection
of at least one selected input. Fill the other rows with ordinary words.
The independent vectors in the rank hypothesis may come from any number
of different input words or different values of b. -/

noncomputable section
open Matrix Finset Real
namespace XXZ.Step61.Fixed
open Step37

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {n : ℕ}

private theorem ordinary_input (U : Matrix ι ι ℝ) (hU : Uᵀ * U = 1) (i : ι) :
    ∃ z : ι → ℤ, (Uᵀ *ᵥ realVector z) i ≠ 0 ∧ ∀ s, |realVector z s| ≤ 1 := by
  have h : ∑ t, U t i * U t i = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] using
      congrArg (fun M : Matrix ι ι ℝ => M i i) hU
  obtain ⟨t, _, ht⟩ := exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
  refine ⟨Pi.single t 1, ?_, ?_⟩
  · have he : realVector (Pi.single t 1) = Pi.single t 1 := by
      ext s; by_cases hs : s = t <;> simp [realVector, hs]
    rw [he, mulVec_single_one]
    exact left_ne_zero_of_mul ht
  · intro s
    by_cases hs : s = t <;> simp [realVector, hs]

/-- An independent family produced by operators diagonal in U must use
at least as many eigenlines as there are independent vectors. -/
theorem active_card (U : Matrix ι ι ℝ) (z : κ → ι → ℤ) (d : κ → ι → ℝ)
    (hi : LinearIndependent ℝ (fun k =>
      (U * diagonal (d k) * Uᵀ) *ᵥ realVector (z k))) (G : Finset ι)
    (hG : ∀ k i, (Uᵀ *ᵥ realVector (z k)) i ≠ 0 → i ∈ G) :
    Fintype.card κ ≤ G.card := by
  let L : (G → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    (U.submatrix id (fun i : G => i.val)).mulVecLin
  let a : κ → G → ℝ := fun k i => d k i.val * (Uᵀ *ᵥ realVector (z k)) i.val
  have he : (fun k => (U * diagonal (d k) * Uᵀ) *ᵥ realVector (z k)) = L ∘ a := by
    funext k s
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    let f := fun i => U s i * (d k i * (Uᵀ *ᵥ realVector (z k)) i)
    have hf : ∑ i, f i = ∑ i : G, f i.val := by
      rw [← sum_filter_of_ne (p := fun i => i ∈ G) (by
        intro i _ h
        exact hG k i (right_ne_zero_of_mul (right_ne_zero_of_mul h)))]
      exact sum_subtype _ (by simp) f
    have hdiag : diagonal (d k) *ᵥ (Uᵀ *ᵥ realVector (z k)) =
        fun i => d k i * (Uᵀ *ᵥ realVector (z k)) i := by
      funext i; rw [mulVec_diagonal]
    rw [hdiag]
    exact hf
  rw [he] at hi
  simpa using (LinearIndependent.of_comp L hi).fintype_card_le_finrank

theorem log_lower_of_independent {A : ι → Matrix ι ι ℝ} (ha : IntegralMinors A)
    (U : Matrix ι ι ℝ) (hU : Uᵀ * U = 1) (β : ι → ι → ℝ)
    (hA : ∀ j, A j = U * diagonal (β j) * Uᵀ)
    {P c : ℝ} (hP : 0 < P) (hc : 0 < c) (hg : traceGram A = c * P)
    (H : Finset ι) (hd : Fintype.card ι ≤ 4 ^ n)
    (z : κ → ι → ℤ) (d : κ → ι → ℝ)
    (hi : LinearIndependent ℝ (fun k =>
      (U * diagonal (d k) * Uᵀ) *ᵥ realVector (z k)))
    (hz₀ : ∀ k s, |realVector (z k) s| ≤ 1)
    (hz₁ : ∀ k, ∀ j ∈ H,
      |(Uᵀ *ᵥ realVector (z k)) j| ≤ exp (-γ * n ^ 2 + 4 * n)) :
    2 * γ * n ^ 2 * ((Fintype.card κ : ℝ) - Hᶜ.card) -
      12 * n * (Fintype.card ι : ℝ) - log c ≤ log P := by
  classical
  let G := univ.filter fun i => ∃ k, (Uᵀ *ᵥ realVector (z k)) i ≠ 0
  have hgcard := active_card U z d hi G (fun k i h => mem_filter.mpr ⟨mem_univ i, k, h⟩)
  have hx (i : ι) : ∃ x : ι → ℤ, (Uᵀ *ᵥ realVector x) i ≠ 0 ∧
      (∀ s, |realVector x s| ≤ 1) ∧ (i ∈ G → ∃ k, x = z k) := by
    by_cases h : i ∈ G
    · obtain ⟨k, hk⟩ := (mem_filter.mp h).2
      exact ⟨z k, hk, hz₀ k, fun _ => ⟨k, rfl⟩⟩
    · obtain ⟨x, h₁, h₂⟩ := ordinary_input U hU i
      exact ⟨x, h₁, h₂, fun hi => (h hi).elim⟩
  choose x h₁ h₂ h₃ using hx
  have h₄ (i : ι) (hi : i ∈ G) (j : ι) (hj : j ∈ H) :
      |(Uᵀ *ᵥ realVector (x i)) j| ≤ exp (-γ * n ^ 2 + 4 * n) := by
    obtain ⟨k, hk⟩ := h₃ i hi
    rw [hk]
    exact hz₁ k j hj
  refine le_trans ?_ (log_lower ha U hU β hA hP hc hg G H hd x h₁ h₂ h₄)
  have hcount : (Fintype.card κ : ℝ) - Hᶜ.card ≤ H.card - (Gᶜ.card : ℝ) := by
    have h₀ : Fintype.card κ + Gᶜ.card ≤ H.card + Hᶜ.card := by
      rw [card_add_card_compl, ← card_add_card_compl G]
      exact Nat.add_le_add_right hgcard Gᶜ.card
    linarith [show (Fintype.card κ : ℝ) + Gᶜ.card ≤ H.card + (Hᶜ.card : ℝ) by exact_mod_cast h₀]
  have := γ_pos
  linarith [mul_le_mul_of_nonneg_left hcount (show (0 : ℝ) ≤ 2 * γ * n ^ 2 by positivity)]

end XXZ.Step61.Fixed
