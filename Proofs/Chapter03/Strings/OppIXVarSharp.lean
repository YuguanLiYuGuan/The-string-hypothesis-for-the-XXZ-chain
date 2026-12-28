import StringsIX.OppIXVarLength

/-! With a geometric majorant for each length we can sum the
Hilbert--Schmidt seminorms directly. This removes the logarithmic
factor of the finite cutoff argument. Only the number-preserving
estimates in uniformBulk are used.

This proof uses CoreNorm.triangle and VarIXSeries.series_tail in this
project. The geometric series and tsum_star are supplied by mathlib4
(fc4f59e577feb1a4956671bc04ac18aaaf8cd842, Apache-2.0, Lean 4.36.0).
The derivation of uniformBulk under separate hypotheses is recorded in
checks/StringsIX/CompactIX.md. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open Filter hiding join
open Centered Centered.Cluster
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 420000
variable {b w z Δ B C γ δ J D : ℝ} {H : Product.State} {n k : ℕ}
  {X : (k : ℕ) → Physical (k+1)} {r : Bool}

variable {S : Product.State}

theorem block_triangle {ι : Type} (T : ι → Physical n) (s : Finset ι) :
    freeNorm S (∑ i ∈ s, T i) ≤ ∑ i ∈ s, freeNorm S (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [freeNorm,weighted,square]
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (triangle ..).trans (add_le_add le_rfl ih)

def blockCost (B C γ δ : ℝ) :=
  lengthCost B C γ δ * seriesCost 1 (δ/4) + seriesCost B δ * δ⁻¹

theorem blockCost_nonneg (hb : 0 ≤ B) (hd : 0 < δ) (C γ : ℝ) :
    0 ≤ blockCost B C γ δ := by
  have h₁ : 0 ≤ seriesCost 1 (δ/4) := zero_le_one.trans (seriesCost_ge zero_le_one (by positivity))
  have h₂ := hb.trans (seriesCost_ge hb hd)
  unfold blockCost lengthCost
  positivity

theorem length_sum {Y : (k : ℕ) → Fin (n-k) → Physical n} {u : ℕ → ℂ}
    (hn : 1 ≤ n) (hH : IsSelfAdjoint (H n)) (hb : 0 ≤ B)
    (hc : 1 ≤ C) (hg : 0 < γ) (hd : 0 < δ)
    (h : ∀ k, Centered.Local (H n) k (Y k) (u k) B C γ)
    (he : ∀ k i, freeNorm (Gibbs.root H) (Y k i) ≤ B * Real.exp (-δ*k))
    (hu : ∀ k, ‖u k‖ ≤ B * Real.exp (-δ*k))
    (ht : TwoPoint (H n) C γ) :
    freeNorm (Gibbs.root H) (mainTerm Y n (∑' k, u k)) ≤
      blockCost B C γ δ * Real.sqrt n := by
  rw [mainTerm_decomposition Y u,blockCost,add_mul]
  refine (triangle ..).trans (add_le_add ?_ ?_)
  · refine (block_triangle _ _).trans ?_
    refine (sum_le_sum fun (k : Fin n) _ =>
      length_bound hn hH k.isLt.le hb hc hg hd (h k.val) (he k.val) (hu k.val) ht).trans ?_
    rw [← Finset.mul_sum,mul_right_comm (lengthCost B C γ δ) (seriesCost 1 _)]
    have hD : 0 ≤ lengthCost B C γ δ := Real.sqrt_nonneg _
    exact mul_le_mul_of_nonneg_left
      (geometric_subset (show 0 < δ/4 by positivity) (univ : Finset (Fin n)) Fin.val Fin.val_injective.injOn) (by positivity)
  rw [freeNorm,weighted_scalar hH,Real.sqrt_sq (norm_nonneg _),norm_mul,Complex.norm_natCast]
  have hp := hb.trans (seriesCost_ge hb hd)
  refine (mul_le_mul_of_nonneg_left (series_tail hd hu n) (Nat.cast_nonneg n)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (geometric_linear hd n) hp).trans ?_
  apply le_mul_of_one_le_right (by positivity)
  exact Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by exact_mod_cast hn))

theorem length_sum_both {Y : Translates} {u : ℕ → ℂ}
    (hn : 1 ≤ n) (hH : ∀ m, IsSelfAdjoint (H m)) (hb : 0 ≤ B)
    (hc : 1 ≤ C) (hg : 0 < γ) (hd : 0 < δ)
    (h : Centered.Returns H Y B δ)
    (ho : OnePoint H Y u C γ) (ht : TwoPoint (H n) C γ) :
    let A := mainTerm (Y n) n (∑' k, u k)
    freeNorm (Gibbs.root H) A + freeNorm (Gibbs.root H) Aᴴ ≤
      (2 * blockCost B C γ δ) * Real.sqrt n := by
  have hl := h.local_bound hH hb hd (zero_le_one.trans hc) hg ho n
  have hu := h.bulk hH (zero_le_one.trans hc) hg ho
  dsimp only
  rw [mul_assoc,two_mul]
  refine add_le_add (length_sum hn (hH n) hb hc hg hd hl (h.decay n) hu ht) ?_
  rw [mainTerm_adjoint,tsum_star]
  refine length_sum hn (hH n) hb hc hg hd (fun k => (hl k).adjoint (hH n))
    (h.adjoint n) ?_ ht
  intro k
  rw [norm_star]
  exact hu k

/-- Both adjoints with one field neighbourhood and one constant.
The empty chain contributes the zero matrix. -/
theorem blockDifference_sqrt (hu : uniformBulk b z Δ) (hX : ∀ k, Preserves (X k))
    (hb : ∀ k, ‖X k‖ ≤ B) (hd : 0 < δ)
    (he : ∀ᶠ w in 𝓝 z, ∀ k, freeNorm (rootAt b w Δ) (X k) +
      freeNorm (rootAt b w Δ) (X k)ᴴ ≤ B * Real.exp (-δ*k)) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ w in 𝓝 z, ∀ n : ℕ, ∀ r : Bool,
      let A := blockDifference r X b w Δ n
      freeNorm (rootAt b w Δ) A + freeNorm (rootAt b w Δ) Aᴴ ≤ D * Real.sqrt n := by
  have hB := (norm_nonneg _).trans (hb 0)
  obtain ⟨J,hJ⟩ := field_bound b z Δ
  obtain ⟨C,γ,hC,hg,hw⟩ := hu
  let B' := (1+cutConstant J)*B
  have hb' : 0 ≤ B' := by have hp := cutConstant_pos J; unfold B'; positivity
  have hp := blockCost_nonneg hb' hd C γ
  refine ⟨2 * blockCost B' C γ δ + 1,by positivity,?_⟩
  filter_upwards [hw,he,hJ] with w ha he' hj n r
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [blockDifference_zero,freeNorm,weighted,square]
  dsimp only
  rw [blockDifference_order]
  have hr := (block_local_returns hX hb he').xxz hB hj (translates_inserted false X)
  refine (length_sum_both hn (free_self b w Δ) hb' hC hg hd hr (ha.1 X hX) (ha.2 n)).trans ?_
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)

theorem blockDifference_succ (hu : uniformBulk b z Δ) (hX : ∀ k, Preserves (X k))
    (hb : ∀ k, ‖X k‖ ≤ B) (hd : 0 < δ)
    (he : ∀ᶠ w in 𝓝 z, ∀ k, freeNorm (rootAt b w Δ) (X k) +
      freeNorm (rootAt b w Δ) (X k)ᴴ ≤ B * Real.exp (-δ*k)) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ w in 𝓝 z, ∀ n : ℕ, ∀ r : Bool,
      let A := blockDifference r X b w Δ n
      freeNorm (rootAt b w Δ) A + freeNorm (rootAt b w Δ) Aᴴ ≤ D * Real.sqrt (n+1) := by
  obtain ⟨D,hD,h⟩ := blockDifference_sqrt hu hX hb hd he
  refine ⟨D,hD,?_⟩
  filter_upwards [h] with w hw n r
  exact (hw n r).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one)) hD.le)

#print axioms XXZ.StringsIX.Resonance.Model.block_triangle
#print axioms XXZ.StringsIX.Resonance.Model.blockCost_nonneg
#print axioms XXZ.StringsIX.Resonance.Model.length_sum
#print axioms XXZ.StringsIX.Resonance.Model.length_sum_both
#print axioms XXZ.StringsIX.Resonance.Model.blockDifference_sqrt
#print axioms XXZ.StringsIX.Resonance.Model.blockDifference_succ
end XXZ.StringsIX.Resonance.Model
end
