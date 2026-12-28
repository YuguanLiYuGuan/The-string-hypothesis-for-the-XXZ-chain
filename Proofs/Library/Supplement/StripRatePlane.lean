import AFURate
import Bridge.StepsRateAxis
import Bridge.StepsLocalLimit
/-! Compact inverse-temperature estimate in Proposition 3.8, adapted from Bridge/StepsRatePlane.lean. -/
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
variable {M : ℕ} {ph : Bool} {t T : ℝ} (per : Bool) (a g β : ℝ) {ε : ℝ} (hε : 0 < ε) {K : Set ℂ} (hK : IsCompact K)
  (hKU : K ⊆ offLines T {0})
  (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 → 0 < Real.cos (Line.phase ph) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
  (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, T ≤ |k*t-j*π|)

include hε hK hKU hp hd in
theorem rate_of_row_compact {X : Type} [Fintype X] (l r : X → Aux (M+1) × Aux (M+1)) {A : ℂ → X → ℂ → ℂ}
    (hA : ∀ u : ℂ, u.re ≠ 0 → ∃ C : ℝ, ∀ᶠ v in 𝓝 u, ∀ x, ‖A v x 0‖ + ‖deriv (A v x) 0‖ ≤ C)
    (hres : ∀ (L : ℕ) (u d : ℂ), u.re ≠ 0 → residual per (M+1) L t a g u d =
      ∑ x, insertR per (localF Complex.sinh (M+1) (Line.anisotropy t) u) (A u) l r d L x) :
    ∃ C : ℝ, ∀ b : ℝ, |b| ≤ β → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m) (q : ∀ L, Coeff L (m L))
      (s : ℕ → ℝ) [∀ L, Nonempty (Sector L (m L))], (∀ᶠ L : ℕ in atTop, ε * L ≤ m L ∧ (m L:ℝ) ≤ (1-ε) * L) →
      (∀ L, Fixed per L (m L) t a g (V L) (f L) (q L)) →
      (∀ᶠ L in atTop, HasDerivAt (pressure b (Real.cos t)) ((m L:ℝ)/L - 1/2) (s L)) →
      RateDer (gibbs per t a g V b) t (Line.phase ph) (fun L => (ends per a g).h Complex.sinh Complex.cosh (t * Complex.I) L)
        (fun L i => fusedT (ends per a g) Complex.sinh Complex.cosh t L (f L i)) (M+2) (fun L => (ends per a g).r * L)
        (fun L => dMean M t ph b (s L)) K C := by
  have hn0 : Complex.sinh (Complex.I * t) ≠ 0 := Twisted.sinh_ne hp
  have hc : Continuous fun ζ : ℂ => ζ + (Line.phase ph : ℂ) * Complex.I := by fun_prop
  have hU : ∀ ζ ∈ K, ζ + (Line.phase ph : ℂ) * Complex.I ∈ Twisted.domain ph T := fun ζ hζ => maps_phase ph T (hKU hζ)
  obtain ⟨C, L₀, hL₀, H₁⟩ := insert_compact
    (H := fun ζ => localF Complex.sinh (M+1) (Line.anisotropy t) (Twisted.start M t (ζ + (Line.phase ph : ℂ) * Complex.I)))
    (a := fun ζ => A (Twisted.start M t (ζ + (Line.phase ph : ℂ) * Complex.I))) (d := fun b w ζ => dMean M t ph b w ζ)
    hK β (Real.cos t) (if per then 0 else a) (if per then 0 else g) (if per then a else 0) per hε zero_le_one per l r
    (fun ζ₀ h0 => by
      obtain ⟨R, D, -, -, h1⟩ := start_local_bounds (hU ζ₀ h0) hp hd
      obtain ⟨C₂, h2⟩ := hA _ (strip_off (hU ζ₀ h0).1 M t)
      refine ⟨max R C₂, ?_⟩
      filter_upwards [(hc.tendsto ζ₀).eventually h1, (((Twisted.start_continuous M t).comp hc).tendsto ζ₀).eventually h2]
        with ζ k1 k2
      exact ⟨fun n i j => by rw [PairAxis.passR_sinh]; exact (k1.1 false i j n).trans (le_max_left _ _),
        fun x => (k2 x).trans (le_max_right _ _)⟩)
    (fun Z => by apply from_box; exact fun hb hz => pass_strip_uniform hp hd hb hz hK hKU)
  refine ⟨C, fun b hβ m V f q s _ hw hF hs => ?_⟩
  filter_upwards [at_fixed hn0 hF, hw, eventually_ge_atTop L₀, hs] with L h1 h2 h3 h4 ζ hζ
  have hL0 : 0 < L := hL₀.trans_le h3
  have hu := strip_off (hU ζ hζ).1 M t
  have h5 := H₁ b hβ L h3 (m L) h2.1 h2.2 (s L) h4 (spinBasis (V L)) (StringsIX.Resonance.Opp.General.levels per t a g V L) h1 ζ hζ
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

include hε hK hKU hp hd in
theorem der_rate_phase_compact :
    ∃ C : ℝ, ∀ b : ℝ, |b| ≤ β → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m) (q : ∀ L, Coeff L (m L))
      (s : ℕ → ℝ) [∀ L, Nonempty (Sector L (m L))], (∀ᶠ L : ℕ in atTop, ε * L ≤ m L ∧ (m L:ℝ) ≤ (1-ε) * L) →
      (∀ L, Fixed per L (m L) t a g (V L) (f L) (q L)) →
      (∀ᶠ L in atTop, HasDerivAt (pressure b (Real.cos t)) ((m L:ℝ)/L - 1/2) (s L)) →
      RateDer (gibbs per t a g V b) t (Line.phase ph) (fun L => (ends per a g).h Complex.sinh Complex.cosh (t * Complex.I) L)
        (fun L i => fusedT (ends per a g) Complex.sinh Complex.cosh t L (f L i)) (M+2) (fun L => (ends per a g).r * L)
        (fun L => dMean M t ph b (s L)) K C := by
  cases per
  · exact rate_of_row_compact false a g β hε hK hKU hp hd lOpen rOpen (A := edgeWeight (Inversion.Reorder.Fusion.Ends.mk t a g) (M+1))
      (fun u hu => StringsIX.Resonance.Opp.edgeWeight_local _ hu (M+1)) fun L u d hu =>
        (StringsIX.Resonance.Opp.General.open_error (Twisted.sinh_ne hp) hu (M+1) L a g d).trans
          (Finset.sum_congr rfl fun x _ => insertion_eq (M+1) L _ u d _ x)
  · refine rate_of_row_compact true a g β hε hK hKU hp hd (fun i => (i,i)) (fun i => (i,i)) (A := fun _ i _ => twistW (M+1) a i)
      (fun u _ => ⟨∑ i, ‖twistW (M+1) a i‖, Eventually.of_forall fun v i => ?_⟩) fun L u d _ =>
        (StringsIX.Resonance.Opp.General.periodic_error (M+1) L t a g u d).trans (period_eq (M+1) L _ u d a)
    rw [deriv_const, norm_zero, add_zero]
    exact Finset.single_le_sum (f := fun i => ‖twistW (M+1) a i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
end Strip

theorem der_rate_plane_compact {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α) (per : Bool) (a g β : ℝ)
    {ε : ℝ} (hε : 0 < ε) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines (π * (row α j).c) {0}) :
    ∃ C : ℝ, ∀ b : ℝ, |b| ≤ β → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m) (q : ∀ L, Coeff L (m L))
      (s : ℕ → ℝ) [∀ L, Nonempty (Sector L (m L))], (∀ᶠ L : ℕ in atTop, ε * L ≤ m L ∧ (m L:ℝ) ≤ (1-ε) * L) →
      (∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L)) →
      (∀ᶠ L in atTop, HasDerivAt (pressure b (Real.cos (π*α))) ((m L:ℝ)/L - 1/2) (s L)) →
      RateDer (gibbs per (π*α) a g V b) (π*α) (Ang.phD α j)
        (fun L => (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L)
        (fun L i => fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (f L i)) (dimR α j) (fun L => (ends per a g).r * L)
        (fun L => dMean (dimR α j - 2) (π*α) (parityD α j) b (s L)) K C := by
  obtain ⟨M, hM, hp, hd⟩ := row_conditions h0 h1 hj hj2
  obtain ⟨k, hk⟩ := phase_parity α j
  rw [hM]
  obtain ⟨C, hC⟩ := der_rate_phase_compact per a g β hε hK hKU hp hd
  refine ⟨C, fun b hβ m V f q s _ hw hF hs => (hC b hβ m V f q s hw hF hs).mono fun L h2 ζ hζ =>
    le_trans (le_of_eq (lintegral_congr fun i => ?_)) (h2 ζ hζ)⟩
  have hQ := fixed_solves (hF L) i
  beta_reduce
  rw [Bax.shiftD_phase (Bax.wron_shift (Bax.sgn_sq L _) (Bax.hh_pi _ _ (M+2)) (hQ.fused_pi 0 (M+2)) (hQ.fused_pi 1 (M+2+1))) hk,
    Bax.shiftD_phase (Bax.quot_shift (Bax.sgn_sq L _) (Bax.hh_pi _ _ (M+2)) (hQ.fused_pi 0 (M+2)) (hQ.fused_pi 1 (M+2+1))) hk]
  rfl

#print axioms der_rate_phase_compact
#print axioms der_rate_plane_compact
end XXZ.AnnalsGibbs.TBA.Bridge.Steps.CompactPass
end
