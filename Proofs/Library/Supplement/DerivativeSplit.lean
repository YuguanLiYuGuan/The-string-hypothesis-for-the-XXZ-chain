import Bridge.StepsNormDerPlane
import Bridge.StepsNormDerAxis

/-! Compact estimates for the two terms of the derivative. The constants
are chosen before the prefactors and the functions in the sector.
Adapted from Bridge/StepsNormDer.lean lines 47–109. -/
set_option maxHeartbeats 850000
set_option autoImplicit false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang Inv
namespace CompactSplit
variable {U : Set ℂ} {G : ℂ → ℂ}

theorem split {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) (hU : IsOpen U)
    (hG : DifferentiableOn ℂ G U) (hG0 : ∀ ζ ∈ U, G ζ ≠ 0) :
    ∃ W, IsCompact W ∧ W ⊆ U ∧ ∀ C₁ C₂ C₃ : ℝ, ∃ C : ℝ,
    ∀ {Ω : ℕ → Type} {c : ℂ → ℂ} {A B : ∀ L, Ω L → ℂ → ℂ} {n : ℕ → ℕ},
    DifferentiableOn ℂ c U → (∀ ζ ∈ U, c ζ ≠ 0) →
    (∀ L ω, DifferentiableOn ℂ (A L ω) U) → (∀ L ω, DifferentiableOn ℂ (B L ω) U) →
    (∀ ζ ∈ W, ∀ L ω, ‖Inv.quot (fun z => c z * G z ^ n L) (A L ω) (B L ω) ζ‖ ≤ C₁) →
    (∀ ζ ∈ K, ∀ L ω, ‖Inv.wron (fun z => c z * G z ^ n L) (A L ω) (B L ω) ζ / (2 * (n L : ℂ))‖ ≤ C₂) →
    (∀ ζ ∈ K, ‖logDeriv c ζ‖ ≤ C₃) →
    ∀ ζ ∈ K, ∀ L ω, ‖A L ω ζ * deriv (B L ω) ζ / (c ζ * G ζ ^ n L) / (n L : ℂ)‖ ≤ C ∧
        ‖deriv (A L ω) ζ * B L ω ζ / (c ζ * G ζ ^ n L) / (n L : ℂ)‖ ≤ C := by
    obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
    refine ⟨_, hK.cthickening, hrU, fun C₁ C₂ C₃ => ?_⟩
    have l2 : ContinuousOn (logDeriv G) K := ((hG.deriv hU).continuousOn.div hG.continuousOn hG0).mono hKU
    obtain ⟨C₄, h4⟩ := hK.exists_bound_of_continuousOn l2
    refine ⟨|C₂| + (|C₁| / r + |C₁| * (|C₃| + |C₄|)) / 2, ?_⟩
    intro Ω c A B n hc hc0 hA hB h1' h2' h3 ζ hζ L ω
    have hζU := hKU hζ
    have hsub : Metric.closedBall ζ r ⊆ Metric.cthickening r K := Metric.closedBall_subset_cthickening hζ r
    rcases Nat.eq_zero_or_pos (n L) with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero, div_zero, norm_zero]
      exact ⟨by positivity, by positivity⟩
    have dp : DifferentiableOn ℂ (Inv.quot (fun ζ => c ζ * G ζ ^ n L) (A L ω) (B L ω)) U :=
      ((hA L ω).mul (hB L ω)).div (hc.mul (hG.pow _)) fun ζ hζ => mul_ne_zero (hc0 ζ hζ) (pow_ne_zero _ (hG0 ζ hζ))
    have b1 : ‖deriv (Inv.quot (fun ζ => c ζ * G ζ ^ n L) (A L ω) (B L ω)) ζ‖ ≤ |C₁| / r :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (dp.diffContOnCl_ball (hsub.trans hrU)) fun w hw =>
        (h1' w (hsub (Metric.sphere_subset_closedBall hw)) L ω).trans (le_abs_self _)
    have b2 : ‖Inv.quot (fun ζ => c ζ * G ζ ^ n L) (A L ω) (B L ω) ζ‖ ≤ |C₁| :=
      (h1' ζ (Metric.self_subset_cthickening K hζ) L ω).trans (le_abs_self _)
    have b3 := (h2' ζ hζ L ω).trans (le_abs_self C₂)
    have e := quot_deriv_all hU hc hc0 hG hG0 (n L) (hA L ω) (hB L ω) hζU
    have b4 := (h3 ζ hζ).trans (le_abs_self C₃)
    have b5 := (h4 ζ hζ).trans (le_abs_self C₄)
    have hN : (1:ℝ) ≤ ‖(n L : ℂ)‖ := by rw [Complex.norm_natCast]; exact_mod_cast h0
    have hN0 : (n L : ℂ) ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hN)
    have c0 := hc0 ζ hζU
    have G0 := pow_ne_zero (n L) (hG0 ζ hζU)
    have s1 : ∀ x : ℂ, ‖x / (n L : ℂ)‖ ≤ ‖x‖ := fun x => by rw [norm_div]; exact div_le_self (norm_nonneg _) hN
    beta_reduce at b3
    unfold Inv.wron at b3
    unfold Inv.quot at b1 b2 e
    beta_reduce at b1 b2 b3 e
    generalize deriv (fun ζ => A L ω ζ * B L ω ζ / (c ζ * G ζ ^ n L)) ζ = P at b1 e
    generalize logDeriv c ζ = x at b4 e
    generalize logDeriv G ζ = y at b5 e
    generalize G ζ ^ n L = u at *
    generalize (n L : ℂ) = N at *
    have t1 : ‖(P / N + A L ω ζ * B L ω ζ / (c ζ * u) * (x / N + y)) / 2‖ ≤ (|C₁| / r + |C₁| * (|C₃| + |C₄|)) / 2 := by
      rw [norm_div, Complex.norm_two]
      gcongr
      refine (norm_add_le _ _).trans (add_le_add ((s1 _).trans b1) ((norm_mul_le _ _).trans ?_))
      exact mul_le_mul b2 ((norm_add_le _ _).trans (add_le_add ((s1 _).trans b4) b5)) (norm_nonneg _) (abs_nonneg _)
    constructor
    · rw [show A L ω ζ * deriv (B L ω) ζ / (c ζ * u) / N = (A L ω ζ * deriv (B L ω) ζ - deriv (A L ω) ζ * B L ω ζ) / (c ζ * u) /
          (2 * N) + (P / N + A L ω ζ * B L ω ζ / (c ζ * u) * (x / N + y)) / 2 by rw [e]; field_simp; ring]
      exact (norm_add_le _ _).trans (add_le_add b3 t1)
    · rw [show deriv (A L ω) ζ * B L ω ζ / (c ζ * u) / N = (P / N + A L ω ζ * B L ω ζ / (c ζ * u) * (x / N + y)) / 2 -
          (A L ω ζ * deriv (B L ω) ζ - deriv (A L ω) ζ * B L ω ζ) / (c ζ * u) / (2 * N) by rw [e]; field_simp; ring]
      exact (norm_sub_le _ _).trans ((add_le_add t1 b3).trans (add_comm _ _).le)

#print axioms split
end CompactSplit
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
