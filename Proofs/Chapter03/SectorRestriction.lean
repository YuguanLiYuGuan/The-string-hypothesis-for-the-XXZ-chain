import AnnalsGibbs.ClaudeTBAHot

/-!
Restricting a mean square to the sector N = M (thermal/04_inversion.tex, lines 12–14).

At b = z = 0 all joint eigenvectors have equal weights. Omitting the terms outside
the sector decreases the sum. The ratio of the two normalizations is the reciprocal
of the binomial probability of the sector. The sector indicator attains equality.
-/

open Filter MeasureTheory
open XXZ.AnnalsGibbs.TBA.Chain

namespace XXZ.Source.SectorRestriction

section Sector

variable {L : ℕ} {A : Matrix (Conf L) (Conf L) ℂ} (B : EigBasis A) {M : ℕ}

/-- The uniform average of a nonnegative function over a nonempty sector is bounded
by its average over all joint eigenvectors times the reciprocal sector probability. -/
theorem sector_average_le (hM : M ≤ L) (f : Conf L → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ sec B M, f i) / ((sec B M).card : ℝ) ≤
      (2 : ℝ)^L / (L.choose M : ℝ) * ((∑ i, f i) / 2^L) := by
  have hcard : 0 < (L.choose M : ℝ) := by exact_mod_cast Nat.choose_pos hM
  rw [card_sec]
  calc
    _ ≤ (∑ i, f i) / (L.choose M : ℝ) :=
      div_le_div_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hf i)
        hcard.le
    _ = _ := by field_simp

/-- In particular the bound holds for squared norms of errors on the eigenvectors. -/
theorem sector_mean_square_le (hM : M ≤ L) {E : Type*} [NormedAddCommGroup E]
    (f : Conf L → E) :
    (∑ i ∈ sec B M, ‖f i‖^2) / ((sec B M).card : ℝ) ≤
      (2 : ℝ)^L / (L.choose M : ℝ) * ((∑ i, ‖f i‖^2) / 2^L) :=
  sector_average_le B hM (fun i => ‖f i‖^2) fun _ => sq_nonneg _

/-- No smaller constant works for all complex errors. The indicator of N = M
has sector mean square one and full mean square equal to the sector probability. -/
theorem sector_mean_square_optimal (hM : M ≤ L) {K : ℝ}
    (hK : ∀ f : Conf L → ℂ, (∑ i ∈ sec B M, ‖f i‖^2) / ((sec B M).card : ℝ) ≤
      K * ((∑ i, ‖f i‖^2) / 2^L)) :
    (2 : ℝ)^L / (L.choose M : ℝ) ≤ K := by
  have hcard : 0 < (L.choose M : ℝ) := by exact_mod_cast Nat.choose_pos hM
  let f : Conf L → ℂ := fun i => if B.M i = M then 1 else 0
  have hf : ∀ i, ‖f i‖^2 = if B.M i = M then (1 : ℝ) else 0 := by
    intro i
    by_cases h : B.M i = M <;> simp [f, h]
  have hs : (∑ i ∈ sec B M, ‖f i‖^2) = (L.choose M : ℝ) := by
    rw [Finset.sum_congr rfl (fun i hi => (hf i).trans (ite_eq_left ((mem_sec B).mp hi)))]
    simp [card_sec]
  have ht : (∑ i, ‖f i‖^2) = (L.choose M : ℝ) := by
    simp only [hf, ← Finset.sum_filter]
    change (∑ _i ∈ sec B M, (1 : ℝ)) = _
    simp [card_sec]
  have h := hK f
  rw [hs, ht, card_sec, div_self hcard.ne', ← mul_div_assoc,
    le_div_iff₀ (by positivity), one_mul] at h
  exact (div_le_iff₀ hcard).mpr h

end Sector

/-- Uniformly over sectors at least ε away from half filling, the optimal factor
is at least exp(cL)/2 for all sufficiently large L. -/
theorem sector_factor_exp_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℕ in atTop, ∀ M : ℕ, M ≤ L →
      ε ≤ |(M : ℝ) / L - 1/2| →
      Real.exp (c * L) / 2 ≤ (2 : ℝ)^L / (L.choose M : ℝ) := by
  -- At b = z = 0 we may take the conserved number operator itself for A.
  let B : ∀ L, EigBasis (num L) :=
    fun L => Classical.choice (exists_eigBasis (num_herm L) (num_cons L))
  obtain ⟨c, hc, htail⟩ := hot_concentration B 0 hε
  refine ⟨c, hc, ?_⟩
  filter_upwards [htail] with L hL
  intro M hM hεM
  have hp : (L.choose M : ℝ) / 2^L ≤ 2 * Real.exp (-(c * L)) := by
    rw [← binomial (B L) M]
    refine (measureReal_mono fun i hi => ?_).trans hL
    change (B L).M i = M at hi
    change ε ≤ |((B L).M i : ℝ) / L - (1 + Real.tanh (0/2)) / 2|
    rwa [hi, zero_div, Real.tanh_zero, add_zero]
  have hcard : 0 < (L.choose M : ℝ) := by exact_mod_cast Nat.choose_pos hM
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (Real.exp_pos _)] at hp
  rw [div_le_div_iff₀ two_pos hcard, mul_comm, mul_comm ((2 : ℝ)^L)]
  exact hp

end XXZ.Source.SectorRestriction
