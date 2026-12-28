import Principal
import Pressure
import Modulus

/-! The twisted spectral radius at zero coupling on the full product L².
At b = 0 only the two empty output records occur. We first calculate the
rows for ordinary functions, then use row_congr before passing to L². -/
noncomputable section
open MeasureTheory Set
open scoped Classical

namespace XXZ.AnnalsGibbs.Original

/-- The support of the row integrand lies in two atoms even when F is an
arbitrary representative. Thus the order of integration can be exchanged. -/
theorem row_zero_site (Δ w : ℂ) (F : Triple → ℂ) (s : Site) :
    row 0 Δ w F (tripleOf s) = transferZero w (F ∘ tripleOf) s := by
  let g (q : Record × Bool) := link 0 Δ w (tripleOf s) (s.right,q) * F (s.right,q)
  have hsub : Function.support g ⊆ {(empty,false), (empty,true)} := by
    rintro ⟨D,l⟩ hg
    by_cases hd : D = empty
    · subst D
      cases l <;> simp
    have hz : (0 : ℂ) ^ D.events.length = 0 := by
      have h := weight_zero D
      rw [ite_eq_right hd] at h
      exact_mod_cast h
    exact (hg (by simp [g, link, hz])).elim
  have hi : Integrable g tailLaw :=
    (integrableOn_iff_integrable_of_support_subset hsub).mp
      (IntegrableOn.of_finite ((finite_singleton _).insert _))
  rw [← transfer_at_zero pathMeasure empty_mass]
  unfold row transfer
  simp_rw [integrand_eq]
  exact (integral_prod_symm _ hi).trans (by rw [integral_count, Fintype.sum_bool, add_comm])

theorem row_zero_cube (Δ w : ℂ) (F : Triple → ℂ) (s : Triple) :
    row 0 Δ w (row 0 Δ w (row 0 Δ w F)) s =
      leading w * row 0 Δ w (row 0 Δ w F) s := by
  by_cases hs : legal s
  · let u : Site := ⟨s.1, s.2.1, s.2.2, hs⟩
    have hc (f : Triple → ℂ) :
        row 0 Δ w f ∘ tripleOf = transferZero w (f ∘ tripleOf) :=
      funext (row_zero_site Δ w f)
    have h2 (f : Triple → ℂ) :
        row 0 Δ w (row 0 Δ w f) s = shape w u * readAtoms w (f ∘ tripleOf) := by
      change row 0 Δ w (row 0 Δ w f) (tripleOf u) = _
      rw [row_zero_site, hc, square]
    rw [h2, h2, hc, read_transfer]
    ring
  · simp [row, link, hs]

/-- The operator identity T³ = (1 + exp w) T² holds on all L² classes,
including at twists for which the scalar vanishes. -/
theorem oneStep_zero_cube (Δ w : ℂ) (F : H) :
    oneStep 0 Δ w (oneStep 0 Δ w (oneStep 0 Δ w F)) =
      leading w • oneStep 0 Δ w (oneStep 0 Δ w F) := by
  have h2 := (oneStep_ae 0 Δ w (oneStep 0 Δ w F)).trans
    (row_congr 0 Δ w (oneStep_ae 0 Δ w F))
  have h3 := (oneStep_ae 0 Δ w (oneStep 0 Δ w (oneStep 0 Δ w F))).trans
    (row_congr 0 Δ w h2)
  apply Lp.ext
  filter_upwards [h3, h2, Lp.coeFn_smul (leading w) (oneStep 0 Δ w (oneStep 0 Δ w F))]
    with s hs ht hu
  rw [hs, hu, Pi.smul_apply, smul_eq_mul, ht, row_zero_cube]

theorem eigenvalue_zero_coupling (Δ w : ℂ) {μ : ℂ} {F : H}
    (hm : μ ≠ 0) (hf : F ≠ 0) (he : oneStep 0 Δ w F = μ • F) :
    μ = leading w := by
  have hn : oneStep 0 Δ w (oneStep 0 Δ w F) ≠ 0 := by
    rw [he, map_smul, he]
    exact smul_ne_zero hm (smul_ne_zero hm hf)
  apply smul_left_injective ℂ hn
  exact (show μ • oneStep 0 Δ w (oneStep 0 Δ w F) =
      oneStep 0 Δ w (oneStep 0 Δ w (oneStep 0 Δ w F)) by
    rw [← map_smul, ← map_smul, ← he]).trans (oneStep_zero_cube Δ w F)

theorem lambda_zero (Δ z : ℝ) : lambda 0 Δ z = 1 + Real.exp z := by
  obtain ⟨u, hu, he⟩ := (principal_complex 0 Δ z).1
  rw [Complex.ofReal_zero] at he
  have hm := Complex.ofReal_ne_zero.mpr (lambda_pos 0 Δ z).ne'
  have hx := eigenvalue_zero_coupling Δ z hm hu he
  exact (congrArg Complex.re hx).trans (leading_real z).1

theorem twist_gap_zero (Δ z : ℝ) {θ : ℝ} (hθ : 0 < |θ|) (ht : |θ| ≤ Real.pi) :
    spectralRadius ℂ (tilt 0 Δ z θ) < ENNReal.ofReal (lambda 0 Δ z) := by
  obtain ⟨u, hu, -⟩ := (principal_complex 0 Δ z).1
  let : Nontrivial H := ⟨⟨u, 0, hu⟩⟩
  rw [tilt, Complex.ofReal_zero]
  refine gap_of_compact_square (compact_oneStep_sq _ _ _) (lambda_pos 0 Δ z) ?_
  intro μ F hf he
  by_cases hm : μ = 0
  · rw [hm, norm_zero]
    exact lambda_pos 0 Δ z
  rw [eigenvalue_zero_coupling _ _ hm hf he, lambda_zero]
  exact spectral_gap z θ hθ ht

end XXZ.AnnalsGibbs.Original
