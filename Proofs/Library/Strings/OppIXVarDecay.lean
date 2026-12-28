import StringsIX.VarIXSeries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine exponential decay in block length with exponential decay
in separation. The comparison works for arbitrary constants uniform
in the field and volume. It permits summation over all lengths. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs.Gibbs.Centered Finset
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 420000
variable {B C γ δ α θ x : ℝ} {N k m : ℕ}

def jointRate (α γ δ : ℝ) := γ*δ / (4*(α+δ))

theorem jointRate_pos (ha : 0 ≤ α) (hg : 0 < γ) (hd : 0 < δ) :
    0 < jointRate α γ δ := by unfold jointRate; positivity

theorem length_distance (ha : 0 ≤ α) (hg : 0 < γ) (hd : 0 < δ) (hb : 0 ≤ B)
    (h₁ : x ≤ B * Real.exp (-δ*k))
    (h₂ : x ≤ B * Real.exp (α*k - γ*m)) :
    x ≤ B * Real.exp (-(δ/2)*k) * Real.exp (-jointRate α γ δ * m) := by
  let θ := jointRate α γ δ
  have he : θ*(4*(α+δ)) = γ*δ := div_mul_cancel₀ _ (by positivity)
  have hp : 0 ≤ θ := (jointRate_pos ha hg hd).le
  have hl : θ ≤ γ/2 := by
    apply le_of_mul_le_mul_right _ (show 0 < 4*(α+δ) by positivity)
    rw [he]
    nlinarith only [mul_nonneg hg.le ha, mul_nonneg hg.le hd.le]
  rw [mul_assoc, ← Real.exp_add]
  by_cases h : γ*m ≤ 2*(α+δ)*k
  · refine h₁.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hb)
    apply le_of_mul_le_mul_left _ hg
    change γ * _ ≤ γ * (_ + -θ*m)
    linarith only [mul_le_mul_of_nonneg_left h hp, congrArg (· * (k:ℝ)) he]
  refine h₂.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hb)
  change _ ≤ _ + -θ*m
  linarith only [h, mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) m),
    mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) k)]

theorem geometric_subset (ht : 0 < θ) {ι : Type} (s : Finset ι)
    (f : ι → ℕ) (hf : Set.InjOn f ↑s) :
    (∑ i ∈ s, Real.exp (-θ * (f i : ℝ))) ≤ seriesCost 1 θ := by
  have h := geoms ht 1 0
  simp only [Nat.add_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one, one_mul] at h
  have he := h.summable.sum_le_tsum (s.image f) (fun _ _ => (Real.exp_pos _).le)
  rw [sum_image hf] at he
  exact he.trans_eq h.tsum_eq

/-- Sum the boundary errors by measuring from both endpoints. -/
theorem geometric_boundary (ht : 0 < θ) (N : ℕ) :
    (∑ i : Fin N, Real.exp (-θ * ((min i.val (N-1-i.val) : ℕ):ℝ))) ≤
      2 * seriesCost 1 θ := by
  have h (i : Fin N) : Real.exp (-θ * ((min i.val (N-1-i.val) : ℕ):ℝ)) ≤
      Real.exp (-θ * i.val) + Real.exp (-θ * ((N-1-i.val:ℕ):ℝ)) := by
    rcases le_total i.val (N-1-i.val) with hi|hi
    · rw [min_eq_left hi]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    rw [min_eq_right hi]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  refine (sum_le_sum (s:=univ) fun i _ => h i).trans ?_
  rw [sum_add_distrib,two_mul]
  refine add_le_add (geometric_subset ht univ Fin.val Fin.val_injective.injOn)
    (geometric_subset ht univ (fun i : Fin N => N-1-i.val) ?_)
  intro i _ j _ he
  exact Fin.ext (by dsimp only at he; omega)

/-- For one fixed translate i, the starts of the other translates
are measured separately to its left and to its right. -/
theorem geometric_row (ht : 0 < θ) (i : Fin N) :
    (∑ j : Fin N, Real.exp (-θ * (((i.val-j.val)+(j.val-i.val) : ℕ):ℝ))) ≤
      2 * seriesCost 1 θ := by
  let d (j : Fin N) := (i.val-j.val)+(j.val-i.val)
  let p (j : Fin N) := j.val ≤ i.val
  have h₁ : Set.InjOn d ↑(univ.filter p) := by
    intro j hj k hk he
    simp only [mem_coe,mem_filter,mem_univ,true_and,p] at hj hk
    unfold d at he
    exact Fin.ext (by omega)
  have h₂ : Set.InjOn d ↑(univ.filter (fun j => ¬p j)) := by
    intro j hj k hk he
    simp only [mem_coe,mem_filter,mem_univ,true_and,p] at hj hk
    unfold d at he
    exact Fin.ext (by omega)
  rw [two_mul, ← sum_filter_add_sum_filter_not univ p]
  exact add_le_add (geometric_subset ht _ d h₁) (geometric_subset ht _ d h₂)

/-- Absorb a linear translate-count error by the other half of
an exponential. -/
theorem geometric_linear (hd : 0 < δ) (k : ℕ) :
    (k:ℝ) * Real.exp (-δ*k) ≤ δ⁻¹ := by
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ hd).mpr (by linarith only [Real.add_one_le_exp (δ*k)])

#print axioms XXZ.StringsIX.Resonance.Model.jointRate_pos
#print axioms XXZ.StringsIX.Resonance.Model.length_distance
#print axioms XXZ.StringsIX.Resonance.Model.geometric_subset
#print axioms XXZ.StringsIX.Resonance.Model.geometric_boundary
#print axioms XXZ.StringsIX.Resonance.Model.geometric_row
#print axioms XXZ.StringsIX.Resonance.Model.geometric_linear
end XXZ.StringsIX.Resonance.Model
end
