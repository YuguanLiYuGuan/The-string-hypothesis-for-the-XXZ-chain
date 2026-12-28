import AFJBase

set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option maxHeartbeats 1400000
noncomputable section
open Filter Matrix Real
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace XXZ.AnnalsGibbs.Product.QuotientEstimate
open ScalarQuotient Gibbs Gibbs.Bond PassNorm
open Step61.Site.Fusion Step61.Site.Fusion.Spin.MetricForm.Line

variable {X Z : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Z] [CompactSpace Z]
  {M : ℕ} {η v : X → ℂ} {b z Δ : Z → ℝ}


theorem trig (hb : Continuous b) (hz : Continuous z) (hΔ : Continuous Δ)
    (hl : ∀ s : X, ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ᶠ t in 𝓝 s,
      ScalarQuotient.Bounded M (η t) (v t) B ∧
      ∀ d (p : Equiv.Perm (Fin d)) (i j : Coord (M+1)),
        meanSq (ScalarQuotient.entry (M+1) (η t) (v t) p i j) ≤ B * exp (-γ*d)) :
    Estimates (fun t u => ScalarQuotient.maximum (S b z Δ u) M (η t) (v t)) := by
  obtain ⟨B,γ,hB,hγ,H⟩ := Inversion.Reorder.compact_constants
    (P:=fun t B γ => ScalarQuotient.Bounded M (η t) (v t) B ∧
      ∀ d (p : Equiv.Perm (Fin d)) (i j : Coord (M+1)),
        meanSq (ScalarQuotient.entry (M+1) (η t) (v t) p i j) ≤ B * exp (-γ*d))
    (fun _ _ _ _ _ hp hB' hg h =>
      ⟨fun r a n i j => (h.1 r a n i j).trans hB',
       fun d p i j => (h.2 d p i j).trans (mul_le_mul hB'
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hg) (Nat.cast_nonneg _)))
        (exp_pos _).le (hp.le.trans hB'))⟩) hl
  obtain ⟨C,hρ⟩ := free_actual hb hz hΔ
  refine combine (c:=ScalarQuotient.size M * (ScalarQuotient.size M * (B^2 * B * B^2))) hγ
    (fun _ _ _ => sqrt_nonneg _) ?_
    (fun t u => ScalarQuotient.maximum_cut hρ.pos (hρ.cut u) M (η t) (v t))
  intro d hd
  obtain ⟨D,hD,he⟩ := error hb hz hΔ d
  refine ⟨D * B^2,by positivity,fun t u n hn => ?_⟩
  unfold ScalarQuotient.maximum
  rw [Real.sq_sqrt (ScalarQuotient.peak_nonneg _ _ _ _ _),ScalarQuotient.peak,Finset.sup'_le_iff]
  rintro ⟨r,a,i,j⟩ _
  have ho := (H t).1
  have hv := Gibbs.refresh (S b z Δ u) r (fun m => ScalarQuotient.W M (η t) (v t) r a m i j) d hd _
    (ScalarQuotient.middle_bound (free_middle u) ho ((H t).2 d) r a i j) n hn
  refine hv.trans ?_
  have hE := mul_le_mul (he u n hn) (pow_le_pow_left₀ (norm_nonneg _) (ho r a n i j) 2)
    (sq_nonneg _) (by positivity)
  exact (add_le_add_left hE _).trans_eq (by ring)

#print axioms trig

theorem linear (hb : Continuous b) (hz : Continuous z) (hΔ : Continuous Δ)
    (hl : ∀ s : X, ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ᶠ t in 𝓝 s,
      Rational.Bounded M (η t) (v t) B ∧
      ∀ d (p : Equiv.Perm (Fin d)) (i j : Coord (M+1)),
        meanSq (Rational.entry (M+1) (η t) (v t) p i j) ≤ B * exp (-γ*d)) :
    Estimates (fun t u => Rational.maximum (S b z Δ u) M (η t) (v t)) := by
  obtain ⟨B,γ,hB,hγ,H⟩ := Inversion.Reorder.compact_constants
    (P:=fun t B γ => Rational.Bounded M (η t) (v t) B ∧
      ∀ d (p : Equiv.Perm (Fin d)) (i j : Coord (M+1)),
        meanSq (Rational.entry (M+1) (η t) (v t) p i j) ≤ B * exp (-γ*d))
    (fun _ _ _ _ _ hp hB' hg h =>
      ⟨fun r a n i j => (h.1 r a n i j).trans hB',
       fun d p i j => (h.2 d p i j).trans (mul_le_mul hB'
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hg) (Nat.cast_nonneg _)))
        (exp_pos _).le (hp.le.trans hB'))⟩) hl
  obtain ⟨C,hρ⟩ := free_actual hb hz hΔ
  refine combine (c:=ScalarQuotient.size M * (ScalarQuotient.size M * (B^2 * B * B^2))) hγ
    (fun _ _ _ => sqrt_nonneg _) ?_
    (fun t u => Rational.maximum_cut hρ.pos (hρ.cut u) M (η t) (v t))
  intro d hd
  obtain ⟨D,hD,he⟩ := error hb hz hΔ d
  refine ⟨D * B^2,by positivity,fun t u n hn => ?_⟩
  unfold Rational.maximum
  rw [Real.sq_sqrt (Rational.peak_nonneg _ _ _ _ _),Rational.peak,Finset.sup'_le_iff]
  rintro ⟨r,a,i,j⟩ _
  have ho := (H t).1
  have hv := Gibbs.refresh (S b z Δ u) r (fun m => Rational.W M (η t) (v t) r a m i j) d hd _
    (Rational.middle_bound (free_middle u) ho ((H t).2 d) r a i j) n hn
  refine hv.trans ?_
  have hE := mul_le_mul (he u n hn) (pow_le_pow_left₀ (norm_nonneg _) (ho r a n i j) 2)
    (sq_nonneg _) (by positivity)
  exact (add_le_add_left hE _).trans_eq (by ring)

#print axioms linear
end XXZ.AnnalsGibbs.Product.QuotientEstimate
end
