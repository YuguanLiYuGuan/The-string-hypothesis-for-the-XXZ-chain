import AnnalsGibbs.ClaudeTBAAsgP

/-!
Counting equilibrium states (14_limits.tex, end of Section 7.1).  In a sector with energies E_i and weights
e^{-bE_i} let L⁻¹ log Σ_i e^{-bE_i} → f, and let E_i/L → e in probability.  An event A whose probability tends to one
can be intersected with |E_i/L - e| ≤ ε_L, ε_L → 0 slowly.  Every state in the intersection has probability
exp(-L(f + be + o(1))) uniformly, so the logarithm of its cardinality per site tends to f + be.  By (1.7) this is S_YY.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Filter Set
open scoped Topology ENNReal

namespace XXZ.AnnalsGibbs.TBA.Chain

/-- The weight of a finite set of states. -/
def wsum {ι : Type*} (b : ℝ) (E : ι → ℝ) (A : Finset ι) : ℝ := ∑ i ∈ A, Real.exp (-b * E i)

section Bounds
variable {ι : Type*} {b e ε ℓ : ℝ} {E : ι → ℝ} {A : Finset ι}

theorem wsum_nonneg (b : ℝ) (E : ι → ℝ) (A : Finset ι) : 0 ≤ wsum b E A := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

theorem wsum_pos (h : A.Nonempty) : 0 < wsum b E A := Finset.sum_pos (fun _ _ => Real.exp_pos _) h

/-- Upper and lower bounds of the weights in an energy window, for the cardinality. -/
theorem log_card_sub (hℓ : 0 < ℓ) (hA : A.Nonempty) (h : ∀ i ∈ A, |E i / ℓ - e| ≤ ε) :
    |Real.log A.card / ℓ - (Real.log (wsum b E A) / ℓ + b * e)| ≤ |b| * ε := by
  have hc : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
  have h1 : ∀ i ∈ A, |-b * E i + ℓ * (b * e)| ≤ ℓ * (|b| * ε) := fun i hi => by
    have e1 : -b * E i + ℓ * (b * e) = -(ℓ * b) * (E i / ℓ - e) := by field_simp; ring
    rw [e1, abs_mul, abs_neg, abs_mul, abs_of_pos hℓ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)) hℓ.le
  have up : wsum b E A ≤ A.card * Real.exp (ℓ * (|b| * ε) - ℓ * (b * e)) := by
    unfold wsum
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun i hi => Real.exp_le_exp.2 (by linarith [(abs_le.1 (h1 i hi)).2])
  have lo : A.card * Real.exp (-(ℓ * (|b| * ε)) - ℓ * (b * e)) ≤ wsum b E A := by
    unfold wsum
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun i hi => Real.exp_le_exp.2 (by linarith [(abs_le.1 (h1 i hi)).1])
  have hw := wsum_pos (b := b) (E := E) hA
  have l1 := Real.log_le_log hw up
  have l2 := Real.log_le_log (by positivity) lo
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at l1 l2
  rw [show Real.log A.card / ℓ - (Real.log (wsum b E A) / ℓ + b * e) =
    (Real.log A.card - Real.log (wsum b E A) - ℓ * (b * e)) / ℓ by field_simp; ring, abs_div, abs_of_pos hℓ,
    div_le_iff₀ hℓ, abs_le]
  constructor <;> linarith

end Bounds

variable {ι : ℕ → Type*} {ℓ : ℕ → ℝ} {E : ∀ L, ι L → ℝ} {S : ∀ L, Finset (ι L)} {b f e : ℝ}

/-- The number of states in an event of probability tending to one inside a shrinking energy window. -/
theorem count_window (hℓ : Tendsto ℓ atTop atTop)
    (hZ : Tendsto (fun L => Real.log (wsum b (E L) (S L)) / ℓ L) atTop (𝓝 f)) {A : ∀ L, Finset (ι L)}
    (hP : Tendsto (fun L => wsum b (E L) (A L) / wsum b (E L) (S L)) atTop (𝓝 1)) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hE : ∀ᶠ L in atTop, ∀ i ∈ A L, |E L i / ℓ L - e| ≤ ε L) :
    Tendsto (fun L => Real.log (A L).card / ℓ L) atTop (𝓝 (f + b * e)) := by
  have h0 : ∀ᶠ L in atTop, 0 < wsum b (E L) (A L) / wsum b (E L) (S L) := hP.eventually (lt_mem_nhds one_pos)
  have hA : ∀ᶠ L in atTop, 0 < wsum b (E L) (A L) ∧ 0 < wsum b (E L) (S L) := h0.mono fun L h => by
    have h1 := wsum_nonneg b (E L) (A L)
    have h2 := wsum_nonneg b (E L) (S L)
    constructor
    · exact h1.lt_of_ne fun h3 => by rw [← h3, zero_div] at h; exact lt_irrefl _ h
    · exact h2.lt_of_ne fun h3 => by rw [← h3, div_zero] at h; exact lt_irrefl _ h
  have hl : Tendsto (fun L => Real.log (wsum b (E L) (A L)) / ℓ L) atTop (𝓝 f) := by
    have h1 : Tendsto (fun L => Real.log (wsum b (E L) (A L) / wsum b (E L) (S L)) / ℓ L) atTop (𝓝 0) := by
      have h2 : Tendsto (fun L => Real.log (wsum b (E L) (A L) / wsum b (E L) (S L))) atTop (𝓝 0) := by
        have h3 := (Real.continuousAt_log one_ne_zero).tendsto.comp hP
        rw [Real.log_one] at h3
        exact h3
      exact h2.div_atTop hℓ
    have h2 := h1.add hZ
    rw [zero_add] at h2
    refine h2.congr' (hA.mono fun L h => ?_)
    rw [Real.log_div h.1.ne' h.2.ne', sub_div, sub_add_cancel]
  have h2 : Tendsto (fun L => |b| * ε L) atTop (𝓝 0) := by simpa using hε.const_mul |b|
  have h3 : Tendsto (fun L => Real.log (A L).card / ℓ L - (Real.log (wsum b (E L) (A L)) / ℓ L + b * e)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [hE, hA, hℓ.eventually_gt_atTop 0] with L h4 h5 h6
    rw [Real.norm_eq_abs]
    refine log_card_sub h6 ?_ h4
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty] at hn
    rw [hn] at h5
    exact lt_irrefl _ (h5.1.trans_eq (Finset.sum_empty))
  have h4 := h3.add (hl.add_const (b * e))
  rw [zero_add] at h4
  exact h4.congr fun L => by ring

open Classical in
/-- **Counting equilibrium states.**  A is any event whose conditional probability in the sector tends to one, and the energy
per site tends to e in probability.  Then there are ε_L → 0 such that the event A and |E_i/L - e| ≤ ε_L has probability tending
to one and contains exp(L(f + be + o(1))) states. -/
theorem count_states (hℓ : Tendsto ℓ atTop atTop)
    (hZ : Tendsto (fun L => Real.log (wsum b (E L) (S L)) / ℓ L) atTop (𝓝 f)) {A : ∀ L, Finset (ι L)} (hAS : ∀ L, A L ⊆ S L)
    (hP : Tendsto (fun L => wsum b (E L) (A L) / wsum b (E L) (S L)) atTop (𝓝 1))
    (hc : ∀ δ : ℝ, 0 < δ → Tendsto (fun L => wsum b (E L) ((S L).filter fun i => δ < |E L i / ℓ L - e|) / wsum b (E L) (S L))
      atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun L => wsum b (E L) ((A L).filter fun i => |E L i / ℓ L - e| ≤ ε L) / wsum b (E L) (S L)) atTop (𝓝 1) ∧
      Tendsto (fun L => Real.log ((A L).filter fun i => |E L i / ℓ L - e| ≤ ε L).card / ℓ L) atTop (𝓝 (f + b * e)) := by
  obtain ⟨κ, h1, h2⟩ := Asg.diagonal (u := fun k L => ENNReal.ofReal
    (wsum b (E L) ((S L).filter fun i => 1 / ((k:ℝ) + 1) < |E L i / ℓ L - e|) / wsum b (E L) (S L))) fun k => by
      have := (ENNReal.continuous_ofReal.tendsto 0).comp (hc (1 / ((k:ℝ) + 1)) (by positivity))
      rwa [ENNReal.ofReal_zero] at this
  obtain ⟨ε, hε⟩ : ∃ ε : ℕ → ℝ, ε = fun L => 1 / ((κ L : ℝ) + 1) := ⟨_, rfl⟩
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    rw [hε]; exact tendsto_one_div_add_atTop_nhds_zero_nat.comp h1
  have h3 : Tendsto (fun L => wsum b (E L) ((S L).filter fun i => ε L < |E L i / ℓ L - e|) / wsum b (E L) (S L)) atTop (𝓝 0) := by
    have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
    rw [ENNReal.toReal_zero] at h4
    refine h4.congr fun L => ?_
    change (ENNReal.ofReal _).toReal = _
    rw [ENNReal.toReal_ofReal (div_nonneg (wsum_nonneg _ _ _) (wsum_nonneg _ _ _)), hε]
  have h5 : Tendsto (fun L => wsum b (E L) ((A L).filter fun i => |E L i / ℓ L - e| ≤ ε L) / wsum b (E L) (S L)) atTop (𝓝 1) := by
    have h6 := hP.sub h3
    rw [sub_zero] at h6
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h6 hP (fun L => ?_) fun L => ?_
    · change _ / _ - _ / _ ≤ _
      rw [← sub_div]
      refine div_le_div_of_nonneg_right ?_ (wsum_nonneg _ _ _)
      have h7 := Finset.sum_filter_add_sum_filter_not (A L) (fun i => |E L i / ℓ L - e| ≤ ε L) fun i => Real.exp (-b * E L i)
      have h8 : ∑ i ∈ (A L).filter (fun i => ¬ |E L i / ℓ L - e| ≤ ε L), Real.exp (-b * E L i) ≤
          wsum b (E L) ((S L).filter fun i => ε L < |E L i / ℓ L - e|) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by
          rw [Finset.mem_filter] at hi ⊢; exact ⟨hAS L hi.1, not_le.1 hi.2⟩) fun _ _ _ => (Real.exp_pos _).le
      unfold wsum at h8 ⊢
      linarith
    · exact div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => (Real.exp_pos _).le) (wsum_nonneg _ _ _)
  exact ⟨ε, hε0, h5, count_window hℓ hZ h5 hε0 (Eventually.of_forall fun L i hi => (Finset.mem_filter.1 hi).2)⟩

#print axioms count_window
#print axioms count_states

end XXZ.AnnalsGibbs.TBA.Chain
