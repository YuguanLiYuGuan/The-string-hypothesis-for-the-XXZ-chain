import StringsIX.ThermoMass
import StringsIX.ThermoPress
import StringsIX.SlopeIXBasic

/-! Exponential concentration from two nearby supporting lines, avoiding
a second derivative assumption. The chosen two fields are independent
of length and boundary. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Filter Product Real XXZ.StringsIX.SlopeIX
set_option maxHeartbeats 1000000
variable {b Δ z u a δ C : ℝ} {n m : ℕ}

theorem tilted_mass (ha : IsSubgradient (pressure b Δ) u a)
    (hc : 16*size b z Δ ≤ C) (hc' : 16*size b u Δ ≤ C)
    (hn : 0 < n) (h : (z-u)*((m:ℝ)/n-1/2-a) ≤ -δ) :
    mass m (freeExponent b z Δ n) ≤ exp (2*uniformCost C-δ*n) := by
  rw [mass_change b Δ z u]
  refine (mul_le_of_le_one_left (exp_pos _).le (mass_upper _ (free_self ..))).trans ?_
  rw [exp_le_exp]
  have h₁ := (abs_le.mp ((pressure_rate b Δ _ hc).2 n hn)).1
  have h₂ := (abs_le.mp ((pressure_rate b Δ _ hc').2 n hn)).2
  have hn' : 0 < (n:ℝ) := by positivity
  have hs := mul_le_mul_of_nonneg_right (ha z) hn'.le
  have ht := mul_le_mul_of_nonneg_right h hn'.le
  rw [mul_assoc,sub_mul _ a,sub_mul _ (1/2),div_mul_cancel₀ _ hn'.ne'] at ht
  linarith only [hs,h₁,h₂,ht]

theorem physical_mass (gL gR φ : ℝ) (periodic : Bool) (ha : IsSubgradient (pressure b Δ) u a)
    {ε : ℝ} (he : 0 < ε) (h : z ≠ u) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ n m : ℕ, 0 < n →
      (u < z → (m:ℝ)/n-1/2 ≤ a-ε) → (z < u → a+ε ≤ (m:ℝ)/n-1/2) →
      mass m (exponent b z Δ gL gR φ periodic n) ≤ A * exp (-(c*n)) := by
  let C := max (16*size b z Δ) (16*size b u Δ)
  let c := |z-u| * ε
  have hc : 0 < c := mul_pos (abs_pos.mpr (sub_ne_zero.mpr h)) he
  refine ⟨cutPrice (bound b z Δ gL gR)*exp (2*uniformCost C),c,?_,hc,?_⟩
  · unfold cutPrice; positivity
  intro n m hn hm hp
  have h' : (z-u)*((m:ℝ)/n-1/2-a) ≤ -c := by
    unfold c
    rcases lt_or_gt_of_ne h with hu|hu
    · rw [abs_of_neg (sub_neg.mpr hu)]
      have hh := mul_le_mul_of_nonpos_left (hp hu) (sub_nonpos.mpr hu.le)
      linarith
    · rw [abs_of_pos (sub_pos.mpr hu)]
      have hh := mul_le_mul_of_nonneg_left (hm hu) (sub_nonneg.mpr hu.le)
      linarith
  refine (mass_ends b z Δ gL gR φ periodic n m).trans ?_
  rw [mul_assoc,←exp_add,←sub_eq_add_neg]
  apply mul_le_mul_of_nonneg_left (tilted_mass ha (le_max_left ..) (le_max_right ..) hn h')
  unfold cutPrice; positivity

#print axioms tilted_mass
#print axioms physical_mass
end XXZ.AnnalsGibbs.Gibbs.Bond
end
