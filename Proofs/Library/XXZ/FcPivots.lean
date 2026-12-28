import Mathlib.Analysis.Complex.Exponential
import Mathlib.Order.BoundedOrder.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The descending comparisons in finite.tex, line 56. The coefficient
identities from the transfer equation and (F) are explicit hypotheses.
The two leading coefficients and both descending inductions are checked here. -/
noncomputable section
namespace XXZ.Step37

/-- L = 2n. The leading coefficient in the Q comparison, after division
by the common nonzero normalization of the transfer relation. -/
def fcQPivot {n : ℕ} (κ : ℝ) (j : Fin n) : ℝ :=
  2 - κ ^ (2*n - 2*j.val) - (κ ^ (2*n - 2*j.val))⁻¹

/-- The leading coefficient of T at degree j in (F). -/
def fcTPivot {n : ℕ} (κ : ℝ) (j : Fin n) : ℝ :=
  ((κ ^ (n-j.val))⁻¹ - κ ^ (n-j.val)) / (κ - κ⁻¹)

theorem fcQPivot_ne {κ : ℝ} (hκ : 1 < κ) {n : ℕ} (j : Fin n) : fcQPivot κ j ≠ 0 := by
  let a := κ ^ (2*n - 2*j.val)
  have ha : 1 < a := one_lt_pow₀ hκ (by omega)
  have ha0 : a ≠ 0 := (zero_lt_one.trans ha).ne'
  have h : fcQPivot κ j = -(a-1)^2 / a := by
    change 2 - a - a⁻¹ = _
    field_simp
    ring
  rw [h]
  exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (sub_ne_zero.mpr ha.ne'))) ha0

theorem fcTPivot_ne {κ : ℝ} (hκ : 1 < κ) {n : ℕ} (j : Fin n) : fcTPivot κ j ≠ 0 := by
  have h : 1 < κ ^ (n-j.val) := one_lt_pow₀ hκ (by omega)
  exact div_ne_zero (sub_ne_zero.mpr ((inv_lt_one_of_one_lt₀ h).trans h).ne)
    (sub_ne_zero.mpr ((inv_lt_one_of_one_lt₀ hκ).trans hκ).ne')

private theorem fc_descending {n : ℕ} (a : Fin n → ℝ) (ha : ∀ j, a j ≠ 0)
    (u v : Fin n → ℂ)
    (hd : ∀ j, (∀ k, j < k → u k = v k) → (a j : ℂ) * (u j - v j) = 0) :
    ∀ j, u j = v j := by
  intro j
  induction j using WellFoundedGT.induction with
  | ind j ih =>
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hd j ih)).resolve_left
      (Complex.ofReal_ne_zero.mpr (ha j)))

/-- Equality of the transfer characters gives the first comparison.
The second compares (F) at fixed site polynomial after Q is recovered.
The inl indices enumerate Q and the inr indices enumerate T. -/
theorem fc_pivots_eq {n : ℕ} {κ : ℝ} (hκ : 1 < κ) (u v : Fin n ⊕ Fin n → ℂ)
    (hQ : ∀ j : Fin n, (∀ k, j < k → u (.inl k) = v (.inl k)) →
      (fcQPivot κ j : ℂ) * (u (.inl j) - v (.inl j)) = 0)
    (hT : (∀ k, u (.inl k) = v (.inl k)) → ∀ j : Fin n,
      (∀ k, j < k → u (.inr k) = v (.inr k)) →
      (fcTPivot κ j : ℂ) * (u (.inr j) - v (.inr j)) = 0) :
    u = v := by
  have h₁ := fc_descending (fcQPivot κ) (fcQPivot_ne hκ)
    (fun i => u (.inl i)) (fun i => v (.inl i)) hQ
  have h₂ := fc_descending (fcTPivot κ) (fcTPivot_ne hκ)
    (fun i => u (.inr i)) (fun i => v (.inr i)) (hT h₁)
  funext i
  exact Sum.rec h₁ h₂ i

/-- On a given fibre of (F), at η > 0, the two comparisons imply
injectivity of the transfer character. No completeness assumption occurs. -/
theorem fc_pivots_injOn {n : ℕ} {η : ℝ} (hη : 0 < η) {τ : Type*}
    (S : Set (Fin n ⊕ Fin n → ℂ)) (χ : (Fin n ⊕ Fin n → ℂ) → τ)
    (hQ : ∀ u ∈ S, ∀ v ∈ S, χ u = χ v → ∀ j : Fin n,
      (∀ k, j < k → u (.inl k) = v (.inl k)) →
      (fcQPivot (Real.exp η) j : ℂ) * (u (.inl j) - v (.inl j)) = 0)
    (hT : ∀ u ∈ S, ∀ v ∈ S, (∀ k, u (.inl k) = v (.inl k)) →
      ∀ j : Fin n, (∀ k, j < k → u (.inr k) = v (.inr k)) →
      (fcTPivot (Real.exp η) j : ℂ) * (u (.inr j) - v (.inr j)) = 0) :
    Set.InjOn χ S := by
  intro u hu v hv he
  exact fc_pivots_eq (Real.one_lt_exp_iff.mpr hη) u v (hQ u hu v hv he) (hT u hu v hv)

end XXZ.Step37
