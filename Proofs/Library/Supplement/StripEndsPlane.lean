import AFUBound
import AFRUTwistAxis
import AFUEnds
import AFURatePlane
import Bridge.StepsRateAxis
import Bridge.StepsLocalLimit
/-! Joint compact boundary and inverse-temperature estimate in Proposition 3.8, adapted from Bridge/StepsRatePlane.lean. -/
set_option maxHeartbeats 1250000
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator InnerProductSpace

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps.CompactPass
open XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed)
open Inversion.Reorder.Fusion
open Inversion.Reorder (Terms)
open Gibbs.Bond (lift_unit pressure)
open Q.Generic (spinBasis)
open StringsIX.Resonance.Opp (Aux insertion twistW edgeWeight)
open StringsIX.Resonance.Opp.General (scale scale_cast mult rn_ne residual residual_action stripFactor stripDen stripProduct
  strip_off strip_difference start_local_bounds at_fixed)
open AxPass (localF derR derC backR backC insertR lOpen rOpen)
open Step61.Site.Fusion.Spin.MetricForm (Line.phase Line.anisotropy)

section Strip
variable {M : ℕ} {ph : Bool} {t T : ℝ} (per : Bool) (β : ℝ) {ε : ℝ} (hε : 0 < ε) {K : Set ℂ} (hK : IsCompact K)
  (hKU : K ⊆ offLines T {0})
  (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 → 0 < Real.cos (Line.phase ph) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
  (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, T ≤ |k*t-j*π|)

include hε hK hKU hp hd in
theorem rate_of_row_ends {X : Type} [Fintype X] (l r : X → Aux (M+1) × Aux (M+1)) (Y : ℝ) :
    ∃ (C : ℝ) (N : ℕ), ∀ a g : ℝ, (per = false → |a| ≤ β ∧ |g| ≤ β) → ∀ A : ℂ → X → ℂ → ℂ,
    (∀ ζ ∈ K, ∀ x, ‖A (Twisted.start M t (ζ + (Line.phase ph : ℂ) * Complex.I)) x 0‖ + ‖deriv (A (Twisted.start M t (ζ + (Line.phase ph : ℂ) * Complex.I)) x) 0‖ ≤ Y) →
    (∀ (L : ℕ) (u d : ℂ), u.re ≠ 0 → residual per (M+1) L t a g u d =
      ∑ x, insertR per (localF Complex.sinh (M+1) (Line.anisotropy t) u) (A u) l r d L x) → ∀ b : ℝ, |b| ≤ β → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m) (q : ∀ L, Coeff L (m L))
      (s : ℕ → ℝ) [∀ L, Nonempty (Sector L (m L))], ∀ L : ℕ, N ≤ L → (ε * L ≤ m L ∧ (m L:ℝ) ≤ (1-ε) * L) →
      (∀ L, Fixed per L (m L) t a g (V L) (f L) (q L)) →
      (HasDerivAt (pressure b (Real.cos t)) ((m L:ℝ)/L - 1/2) (s L)) →
      BoundAt L (gibbs per t a g V b) t (Line.phase ph) (fun L => (ends per a g).h Complex.sinh Complex.cosh (t * Complex.I) L)
        (fun L i => fusedT (ends per a g) Complex.sinh Complex.cosh t L (f L i)) (M+2) (fun L => (ends per a g).r * L)
        (fun L => dMean M t ph b (s L)) K C := by
  have hn0 : Complex.sinh (Complex.I * t) ≠ 0 := Twisted.sinh_ne hp
  have hc : Continuous fun ζ : ℂ => ζ + (Line.phase ph : ℂ) * Complex.I := by fun_prop
  have hU : ∀ ζ ∈ K, ζ + (Line.phase ph : ℂ) * Complex.I ∈ Twisted.domain ph T := fun ζ hζ => maps_phase ph T (hKU hζ)
  obtain ⟨C, L₀, hL₀, H₁⟩ := insert_ends
    (H := fun ζ => localF Complex.sinh (M+1) (Line.anisotropy t) (Twisted.start M t (ζ + (Line.phase ph : ℂ) * Complex.I)))
    (d := fun b w ζ => dMean M t ph b w ζ)
    hK β (Real.cos t) hε zero_le_one per l r Y
    (fun ζ₀ h0 => by
      obtain ⟨R, D, -, -, h1⟩ := start_local_bounds (hU ζ₀ h0) hp hd
      refine ⟨R, ?_⟩
      filter_upwards [(hc.tendsto ζ₀).eventually h1] with ζ k1 n i j
      rw [PairAxis.passR_sinh]
      exact k1.1 false i j n)
    (fun Z => by apply from_box; exact fun hb hz => pass_strip_uniform hp hd hb hz hK hKU)
  refine ⟨C, max 2 L₀, fun a g hends A hY hres b hβ m V f q s _ L hLL h2 hF h4 ζ hζ => ?_⟩
  obtain ⟨hL2,h3⟩ := max_le_iff.mp hLL
  have h1 : Eigen (Real.cos t) (if per then 0 else a) (if per then 0 else g)
      (if per then a else 0) per (spinBasis (V L)) (StringsIX.Resonance.Opp.General.levels per t a g V L) := by
    intro i
    obtain ⟨E,hE⟩ := Lines.frame_energy hL2 hn0 (hF L) i
    let w := Gibbs.Bond.liftVector (spinBasis (V L) i)
    have hu : star w.ofLp ⬝ᵥ w.ofLp = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
          show ‖w‖ = 1 from lift_unit (spinBasis (V L)) i]
      simp
    have hlev : StringsIX.Resonance.Opp.General.levels per t a g V L i = (star w.ofLp ⬝ᵥ ((Gibbs.Bond.reduced (Real.cos t) (if per then 0 else a) (if per then 0 else g)
      (if per then a else 0) per L).mulVec w.ofLp)).re := by cases per <;> rfl
    rw [hlev, hE, dotProduct_smul, hu, smul_eq_mul, mul_one, Complex.ofReal_re]
  have hL0 : 0 < L := hL₀.trans_le h3
  have hu := strip_off (hU ζ hζ).1 M t
  have hl : |if per then (0:ℝ) else a| ≤ β := by cases per; exact (hends rfl).1; simp only [ite_true, abs_zero]; exact (abs_nonneg b).trans hβ
  have hr : |if per then (0:ℝ) else g| ≤ β := by cases per; exact (hends rfl).2; simp only [ite_true, abs_zero]; exact (abs_nonneg b).trans hβ
  have h5 := H₁ _ _ (if per then a else 0) hl hr per (fun ζ => A (Twisted.start M t (ζ + (Line.phase ph : ℂ) * Complex.I))) hY b hβ L h3 (m L) h2.1 h2.2 (s L) h4 (spinBasis (V L)) (StringsIX.Resonance.Opp.General.levels per t a g V L) h1 ζ hζ
    (fun i => StringsIX.SplitIX.difference (scale per L) (stripFactor per M L t a g (f L i) 0)
        (stripFactor per M L t a g (f L i) 1) (stripDen per M L t a g) (ζ + (Line.phase ph : ℂ) * Complex.I) -
      stripProduct per M L t a g (f L i) (ζ + (Line.phase ph : ℂ) * Complex.I) * dMean M t ph b (s L) ζ) fun i => by
      have k1 := residual_action hn0 hu (hF L) (M+1) i (dMean M t ph b (s L) ζ)
      rw [hres L _ _ hu] at k1
      rw [inner_eigen (lift_unit _ _) k1, strip_difference (hU ζ hζ).1 ((hF L).analytic i), scale_cast, one_mul, stripProduct]
      generalize StringsIX.Resonance.Opp.General.product per (M+1) L t a g
        (Twisted.start M t (ζ + (Line.phase ph : ℂ) * Complex.I)) (f L i) = P
      generalize deriv (StringsIX.Resonance.Opp.General.value per (M+1) L t a g
        (Twisted.start M t (ζ + (Line.phase ph : ℂ) * Complex.I)) (f L i)) 0 = Q
      have k2 := rn_ne per hL0
      have k3 : Q / (mult per * L) - P * dMean M t ph b (s L) ζ =
          (Q - mult per * L * dMean M t ph b (s L) ζ * P) / (mult per * L) := by
        generalize mult per * (L:ℂ) = R at k2
        field_simp
      have k4 : (0:ℝ) < L := Nat.cast_pos.2 hL0
      have k5 := AxPass.one_le_mult per
      rw [k3, norm_div, norm_mul (mult per), Complex.norm_natCast, mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left k4.le k5) (norm_nonneg _)
  refine lint_le (StringsIX.Resonance.Opp.General.law per t a g V b)
    (le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h5)
  have e1 := diff_eq per M L t a g (f L i) ph ζ (scale per L)
  have e2 := prod_eq per M L t a g (f L i) ph ζ
  rw [ends_r per a g L, Complex.ofReal_natCast] at e1
  rw [← e1, ← e2, ends_r per a g L]
  rfl


#print axioms rate_of_row_ends
end Strip

end XXZ.AnnalsGibbs.TBA.Bridge.Steps.CompactPass
end
