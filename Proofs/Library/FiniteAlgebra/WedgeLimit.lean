import XXZ.PhaseThreeWedgeRank

/-! Step 61, fixed angle, §5. Combine the finite estimate with a vanishing
loss in the number of independent images, a vanishing proportion of
low-energy columns and a negligible normalization log c. -/

noncomputable section
open Matrix Finset Real Filter
namespace XXZ.Step61.Fixed
open Step33 Step34 Step37

/-- Exactly the entry and overlap bounds required of an input in §5. -/
def GoodInput {n : ℕ} (v : Word n → ℝ) : Prop :=
  (∀ s, v s ∈ ({-1, 0, 1} : Set ℝ)) ∧
  ∀ (E : ℝ) (φ : Word n → ℝ), 0.499 * n ≤ |E| → ∑ s, φ s ^ 2 ≤ 1 →
    (hopping n + (1 / 2 : ℝ) • W n) *ᵥ φ = E • φ →
    |φ ⬝ᵥ v| ≤ exp (-γ * n ^ 2 + 4 * n)

/-- Apply to each of the families in `eventually_chain_overlap`. -/
theorem combination_good {n k : ℕ} {ι ρ : Type} [Fintype ι] [Fintype ρ]
    {A : ρ → ι → ℝ} {e : Fin k → ι → ℤ} (w : ι ↪ Word n) (h : SmallFamily n A e)
    (i : Fin k) (ho : ∀ (E : ℝ) (φ : Word n → ℝ), 0.499 * n ≤ |E| → ∑ s, φ s ^ 2 ≤ 1 →
      (hopping n + (1 / 2 : ℝ) • W n) *ᵥ φ = E • φ →
      |φ ⬝ᵥ combination w (e i)| ≤ exp (-γ * n ^ 2 + 4 * n)) :
    GoodInput (combination w (e i)) := by
  refine ⟨fun s => ?_, ho⟩
  classical
  by_cases hs : ∃ l, w l = s
  · obtain ⟨l, rfl⟩ := hs
    have he := h.entries i l
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with he | he | he <;> simp [combination, realVector, he]
  · push Not at hs
    simp [combination, hs]

private theorem integer_input {n : ℕ} {v : Word n → ℝ} (h : GoodInput v) :
    ∃ z : Word n → ℤ, realVector z = v ∧ ∀ s, |realVector z s| ≤ 1 := by
  have h₀ (s : Word n) : ∃ z : ℤ, (z : ℝ) = v s ∧ |(z : ℝ)| ≤ 1 := by
    have he := h.1 s
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with he | he | he
    · exact ⟨-1, by norm_num [he]⟩
    · exact ⟨0, by norm_num [he]⟩
    · exact ⟨1, by norm_num [he]⟩
  choose z h₁ h₂ using h₀
  exact ⟨z, funext h₁, h₂⟩

/-- Data at X = 1. The basis A is scaled to represent the integral exterior
product. The k operators applied to the good inputs are diagonal in the
same frame U, and their images are required to be independent. -/
structure WedgeData (n k : ℕ) (P : ℝ) where
  A : Word n → Mat n
  U : Mat n
  β : Word n → Word n → ℝ
  E : Word n → ℝ
  c : ℝ
  y : Fin k → Word n → ℝ
  d : Fin k → Word n → ℝ
  pos : 0 < P
  cpos : 0 < c
  gram : traceGram A = c * P
  integral : IntegralMinors A
  orthogonal : Uᵀ * U = 1
  diagonal : ∀ j, A j = U * Matrix.diagonal (β j) * Uᵀ
  eigen : ∀ j, (hopping n + (1 / 2 : ℝ) • W n) *ᵥ Uᵀ j = E j • Uᵀ j
  good : ∀ i, GoodInput (y i)
  independent : LinearIndependent ℝ (fun i => (U * Matrix.diagonal (d i) * Uᵀ) *ᵥ y i)

variable {n k : ℕ} {P : ℝ}

def WedgeData.high (a : WedgeData n k P) : Finset (Word n) :=
  univ.filter fun j => 0.499 * n ≤ |a.E j|

theorem WedgeData.lower (a : WedgeData n k P) :
    2 * γ * n ^ 2 * ((k : ℝ) - a.highᶜ.card) - 12 * n * dimR n - log a.c ≤ log P := by
  choose z he hb using (fun i => integer_input (a.good i))
  have hc : Fintype.card (Word n) = n.centralBinom := sector_card _ _
  have hd := hc.le.trans (Nat.centralBinom_le_four_pow n)
  have hi := a.independent
  have hi' : LinearIndependent ℝ
      (fun i => (a.U * Matrix.diagonal (a.d i) * a.Uᵀ) *ᵥ realVector (z i)) := by
    simp_rw [he]
    exact hi
  have ho (i : Fin k) (j : Word n) (hj : j ∈ a.high) :
      |(a.Uᵀ *ᵥ realVector (z i)) j| ≤ exp (-γ * n ^ 2 + 4 * n) := by
    rw [he]
    refine (a.good i).2 _ _ (mem_filter.mp hj).2 ?_ (a.eigen j)
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using
      (congrArg (fun M : Mat n => M j j) a.orthogonal).le
  have h := log_lower_of_independent a.integral a.U a.orthogonal a.β a.diagonal
    a.pos a.cpos a.gram a.high hd z a.d hi' hb ho
  rw [Fintype.card_fin, hc] at h
  exact h

/-- The combined quantitative inputs left before taking the limit in §5. -/
def WedgeBounds (p : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∃ (k : ℕ) (a : WedgeData n k (p n)),
    (1 - δ) * dimR n ≤ (k : ℝ) ∧ (a.highᶜ.card : ℝ) ≤ δ * dimR n ∧
    log a.c ≤ δ * dimR n * n ^ 2

theorem WedgeBounds.eventually_log {p : ℕ → ℝ} (h : WedgeBounds p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (2 * γ - ε) * dimR n * n ^ 2 ≤ log (p n) := by
  have hγ := γ_pos
  let δ := ε / (4 * γ + 2)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ * (4 * γ + 2) = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [h δ hδ, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (12 / δ))] with n hn hn'
  obtain ⟨k, a, hk, hl, hc⟩ := hn
  have hD : 0 ≤ dimR n := by unfold dimR; positivity
  have hs := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hn')
    (mul_nonneg hD (Nat.cast_nonneg (α := ℝ) n))
  have hr := mul_le_mul_of_nonneg_left (sub_le_sub hk hl)
    (show (0 : ℝ) ≤ 2 * γ * n ^ 2 by positivity)
  refine le_trans ?_ a.lower
  rw [← hd]
  linarith only [hs, hr, hc]

end XXZ.Step61.Fixed
