import AFYFromPhase
import AFYUniform

/-! Estimate P1 is used at a fixed tolerance. The common rescaling
does not have to be bounded away from zero as L tends to infinity. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Set Filter MeasureTheory Raw XXZ.AnnalsGibbs.TBA.Inv
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem inversion_both {N : ℕ} {C : ℝ} {a b p q : ℂ}
    (ha : ‖a‖ ≤ Real.exp (C*N)) (hb : ‖b‖ ≤ Real.exp (C*N))
    (hp : Real.exp (-(C*N)) ≤ ‖p‖) (hq : Real.exp (-(C*N)) ≤ ‖q‖)
    (h : ‖a*b/(p*q)-1‖ ≤ 1/2) : InversionAt N C a ∧ InversionAt N C b :=
  ⟨Or.inr ⟨b,p,q,hb,hp,hq,h⟩,Or.inr ⟨a,p,q,ha,hp,hq,by rwa [mul_comm b a]⟩⟩

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {t φ T : ℝ} {E : Set ℝ} {h : ℕ → ℕ → ℂ → ℂ}
    {F : ∀ n, Ω n → ℕ → ℕ → ℂ → ℂ} {D : ℕ}

/-- The two complementary factors are controlled simultaneously.
The argument ζ may use a nonzero offset inside the strip, as for W±.
The scalar w includes both the edge-index shift and the coordinate power. -/
theorem scaled_estP (he : EstP P t φ T E h F D) {K : Set ℂ} (hc : IsCompact K)
    (hk : K ⊆ offLines T E) :
    ∀ᶠ a : Sigma Ω in likely P, ∀ ζ ∈ K, ∀ (w : ℂ), w ≠ 0 →
      let z := shiftD t φ D ζ
      let A := w * F a.1 a.2 0 D z
      let B := w * F a.1 a.2 1 (D+1) z
      let p := w * h a.1 0 z
      let q := w * h a.1 D z
      ∀ (N : ℕ) (C : ℝ), ‖A‖ ≤ Real.exp (C*N) → ‖B‖ ≤ Real.exp (C*N) →
        Real.exp (-(C*N)) ≤ ‖p‖ → Real.exp (-(C*N)) ≤ ‖q‖ →
        InversionAt N C A ∧ InversionAt N C B := by
  have h₁ : ∀ᶠ a : Sigma Ω in likely P, ¬ ∃ ζ ∈ K,
      1/2 ≤ ‖XXZ.AnnalsGibbs.TBA.Inv.quot (fun z => h a.1 0 z * h a.1 D z)
        (F a.1 a.2 0 D) (F a.1 a.2 1 (D+1)) (shiftD t φ D ζ) - 1‖ := by
    refine (he K hc hk (1/2) (by norm_num)).congr fun n => ?_
    simp only [mem_ofPred_eq, not_not]
  filter_upwards [h₁] with a ha
  intro ζ hζ w hw
  dsimp only
  intro N C hA hB hp hq
  apply inversion_both hA hB hp hq
  rw [rescale_product hw]
  exact le_of_lt (lt_of_not_ge fun hge => ha ⟨ζ,hζ,hge⟩)

#print axioms inversion_both
#print axioms scaled_estP
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
