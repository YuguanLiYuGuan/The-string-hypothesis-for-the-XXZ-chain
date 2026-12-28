import StringsIX.FlipIXRational

/-! Compare the transfer matrices before and after the same spin
transformations that act on the physical Gibbs weights. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative
open Matrix Complex Finset Step33.WallCount Gibbs.Bond.FlipIX
open scoped ComplexConjugate
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 420000
variable {L M : ℕ} {z Ω : ℂ} {l : List (Fin L)}

open Gibbs Gibbs.Bond Energy XXZ.StringsIX.Resonance.Model

theorem invert_sign (x : Step61.Site.Fusion.Spin.Pass.Bits L) :
    Gibbs.Bond.FlipIX.sign (invertBits x) =
      Gibbs.Bond.FlipIX.sign (fun _ : Fin L => true) * Gibbs.Bond.FlipIX.sign x := by
  unfold Gibbs.Bond.FlipIX.sign
  rw [←prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  unfold invertBits
  cases x i
  · exact (mul_one _).symm
  exact (colour_sq i.val true).symm

theorem reverse_turn (X : Product.Physical L) :
    reversal L (alternating L X) = alternating L (reversal L X) := by
  ext x y
  rw [reversal_entry,alternating_entry,alternating_entry,reversal_entry,invert_sign,invert_sign]
  linear_combination (Gibbs.Bond.FlipIX.sign x * X (invertBits x) (invertBits y) *
    Gibbs.Bond.FlipIX.sign y) * sign_sq (fun _ : Fin L => true)

theorem flip_periodic_matrix (L : ℕ) (Δ φ : ℝ) :
    ∃ w : ℂ, ∀ u, periodicMatrix L Δ (-φ) u =
      w • reversal L (periodicMatrix L Δ φ u) := by
  by_cases h : Δ < 0
  · by_cases h₁ : -Δ = 1
    · refine ⟨twist (-(φ+Real.pi*L)),fun u => ?_⟩
      have ht : twist (-φ+Real.pi*L) = twist (-(φ+Real.pi*L)) := by
        rw [show -φ+Real.pi*L = -(φ+Real.pi*L)+Real.pi*L+Real.pi*L by ring,twist_twice]
      simp only [periodicMatrix,ite_eq_left h,ite_eq_left h₁,rationalPer,ht,
        reverse_periodic,alternating_complex,reverse_turn]
    exact ⟨twist (-φ),fun u => by simp only [periodicMatrix,ite_eq_left h,
      ite_eq_right h₁,reverse_periodic]⟩
  exact ⟨twist (-φ),fun u => by simp only [periodicMatrix,ite_eq_right h,reverse_periodic]⟩

theorem flip_open_matrix (L : ℕ) (Δ g k : ℝ) (u : ℂ) :
    openMatrix L Δ (-g) (-k) u = reversal L (openMatrix L Δ g k u) := by
  have hr (z : ℂ) (a g : ℝ) : ratio z a g = coefficient z (I*a) g := rfl
  by_cases h : Δ < 0
  · by_cases h₁ : -Δ = 1
    · simp only [openMatrix,ite_eq_left h,ite_eq_left h₁,rationalOpen,hr,Complex.ofReal_one,mul_one,reverse_turn]
      exact congrArg (alternating L) (reverse_open_fields (down L) 0 I u (-k) (-g))
    simp only [openMatrix,ite_eq_left h,ite_eq_right h₁]
    exact reverse_open_fields (down L) (Energy.scale (-Δ)) (eta (-Δ)) u k g
  simp only [openMatrix,ite_eq_right h,hr]
  exact reverse_open_fields (down L) (Energy.scale Δ) (I*Energy.angle Δ) u k g

theorem rotate_periodic_matrix (L M : ℕ) (Δ φ : ℝ) (h : Δ < 0) (u : ℂ) :
    ∃ w v : ℂ, periodicMatrix L Δ φ u * sector L M =
      w • (alternating L (periodicMatrix L (-Δ) (φ+Real.pi*L) v) * sector L M) := by
  have hd : ¬(-Δ < 0) := not_lt.mpr (neg_nonneg.mpr h.le)
  by_cases hn : -Δ = 1
  · refine ⟨1,u,?_⟩
    simp only [periodicMatrix,ite_eq_left h,ite_eq_left hn,ite_eq_right hd,
      one_smul,rationalPer]
    rw [hn]
    simp [Energy.scale,Energy.angle]
  refine ⟨(-1)^M,-u,?_⟩
  simp only [periodicMatrix,ite_eq_left h,ite_eq_right hn,ite_eq_right hd]
  have ht := (period_of_ne hn).1.periodic_physical (I*Energy.angle (-Δ)) (-u)
    (φ+Real.pi*L) L M
  rw [neg_neg u,twist_twice,←alternating_apply] at ht
  exact ht

theorem rotate_open_matrix (L M : ℕ) (Δ g k : ℝ) (h : Δ < 0) (u : ℂ) :
    ∃ w v : ℂ, openMatrix L Δ g k u * sector L M =
      w • (alternating L (openMatrix L (-Δ) (-g) (-k) v) * sector L M) := by
  have hd : ¬(-Δ < 0) := not_lt.mpr (neg_nonneg.mpr h.le)
  by_cases hn : -Δ = 1
  · refine ⟨1,u,?_⟩
    simp only [openMatrix,ite_eq_left h,ite_eq_left hn,ite_eq_right hd,
      one_smul,rationalOpen]
    rw [hn]
    simp [Energy.scale,Energy.angle]
  refine ⟨-1,-u,?_⟩
  simp only [openMatrix,ite_eq_left h,ite_eq_right hn,ite_eq_right hd]
  have ht := (period_of_ne hn).1.open_fields (I*Energy.angle (-Δ)) (-u) (-k) (-g)
    (l := down L) (Or.inl rfl)
  rw [neg_neg u,neg_neg k,neg_neg g,←alternating_apply] at ht
  rw [neg_one_smul,←neg_mul]
  exact congrArg (· * sector L M) ht

#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.invert_sign
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.reverse_turn
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.flip_periodic_matrix
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.flip_open_matrix
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.rotate_periodic_matrix
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.rotate_open_matrix
end XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative
end
