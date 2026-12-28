import AFUBound
import AFRUTwistAxis
import AFUEndsPlane
import AFNWeights
import Bridge.StepsRateAxis
import Bridge.StepsLocalLimit
/-! Joint compact β and boundary estimate in Proposition 3.8, adapted from Bridge/StepsRatePlane.lean. -/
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
theorem der_rate_phase_all :
    ∃ (C : ℝ) (N : ℕ), ∀ a g : ℝ, (per = false → |a| ≤ β ∧ |g| ≤ β) → ∀ b : ℝ, |b| ≤ β → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m) (q : ∀ L, Coeff L (m L))
      (s : ℕ → ℝ) [∀ L, Nonempty (Sector L (m L))], ∀ L : ℕ, N ≤ L → (ε * L ≤ m L ∧ (m L:ℝ) ≤ (1-ε) * L) →
      (∀ L, Fixed per L (m L) t a g (V L) (f L) (q L)) →
      (HasDerivAt (pressure b (Real.cos t)) ((m L:ℝ)/L - 1/2) (s L)) →
      BoundAt L (gibbs per t a g V b) t (Line.phase ph) (fun L => (ends per a g).h Complex.sinh Complex.cosh (t * Complex.I) L)
        (fun L i => fusedT (ends per a g) Complex.sinh Complex.cosh t L (f L i)) (M+2) (fun L => (ends per a g).r * L)
        (fun L => dMean M t ph b (s L)) K C := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let w (z : (K × Set.Icc (-β) β × Set.Icc (-β) β)) := Twisted.start M t (z.1 + (Line.phase ph : ℂ) * Complex.I)
  have hw : Continuous w := by unfold w; exact (Twisted.start_continuous M t).comp (by fun_prop)
  let p (z : (K × Set.Icc (-β) β × Set.Icc (-β) β)) : ℝ := z.2.1
  let q (z : (K × Set.Icc (-β) β × Set.Icc (-β) β)) : ℝ := z.2.2
  have hp₁ : Continuous p := by unfold p; fun_prop
  have hq₁ : Continuous q := by unfold q; fun_prop
  cases per
  · obtain ⟨Y, -, hY⟩ := EndWeights.plane_bound (α := t) hp₁ hq₁ hw
      (fun z => strip_off (maps_phase ph T (hKU z.1.2)).1 M t) (M+1)
    obtain ⟨C, N, hC⟩ := rate_of_row_ends false β hε hK hKU hp hd lOpen rOpen Y
    refine ⟨C, N, fun a g hab => ?_⟩
    let a' : Set.Icc (-β) β := ⟨a, abs_le.mp (hab rfl).1⟩
    let g' : Set.Icc (-β) β := ⟨g, abs_le.mp (hab rfl).2⟩
    have hy := fun (ζ : ℂ) (hζ : ζ ∈ K) => hY (⟨ζ,hζ⟩,a',g')
    refine hC a g hab (edgeWeight (Inversion.Reorder.Fusion.Ends.mk t a g) (M+1)) hy fun L u d hu =>
      (StringsIX.Resonance.Opp.General.open_error (Twisted.sinh_ne hp) hu (M+1) L a g d).trans
          (Finset.sum_congr rfl fun x _ => insertion_eq (M+1) L _ u d _ x)
  · obtain ⟨Y, -, hY⟩ := EndWeights.per_bound (M+1)
    obtain ⟨C, N, hC⟩ := rate_of_row_ends true β hε hK hKU hp hd (fun x => (x,x)) (fun x => (x,x)) Y
    refine ⟨C, N, fun a g hab => ?_⟩
    refine hC a g hab (fun _ i _ => twistW (M+1) a i) (fun ζ _ x => hY a 0 x) fun L u d _ =>
      (StringsIX.Resonance.Opp.General.periodic_error (M+1) L t a g u d).trans (period_eq (M+1) L _ u d a)

#print axioms der_rate_phase_all
end Strip
theorem der_rate_plane_all {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α) (per : Bool) (β : ℝ)
    {ε : ℝ} (hε : 0 < ε) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines (π * (row α j).c) {0}) :
    ∃ (C : ℝ) (N : ℕ), ∀ a g : ℝ, (per = false → |a| ≤ β ∧ |g| ≤ β) → ∀ b : ℝ, |b| ≤ β → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m) (q : ∀ L, Coeff L (m L))
      (s : ℕ → ℝ) [∀ L, Nonempty (Sector L (m L))], ∀ L : ℕ, N ≤ L → (ε * L ≤ m L ∧ (m L:ℝ) ≤ (1-ε) * L) →
      (∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L)) →
      (HasDerivAt (pressure b (Real.cos (π*α))) ((m L:ℝ)/L - 1/2) (s L)) →
      BoundAt L (gibbs per (π*α) a g V b) (π*α) (Ang.phD α j)
        (fun L => (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L)
        (fun L i => fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (f L i)) (dimR α j) (fun L => (ends per a g).r * L)
        (fun L => dMean (dimR α j - 2) (π*α) (parityD α j) b (s L)) K C := by
  obtain ⟨M, hM, hp, hd⟩ := row_conditions h0 h1 hj hj2
  obtain ⟨k, hk⟩ := phase_parity α j
  rw [hM]
  obtain ⟨C, N, hC⟩ := der_rate_phase_all per β hε hK hKU hp hd
  refine ⟨C, N, fun a g hab b hβ m V f q s _ L hN hw hF hs ζ hζ =>
    le_trans (le_of_eq (lintegral_congr fun i => ?_)) (hC a g hab b hβ m V f q s L hN hw hF hs ζ hζ)⟩
  have hQ := fixed_solves (hF L) i
  beta_reduce
  rw [Bax.shiftD_phase (Bax.wron_shift (Bax.sgn_sq L _) (Bax.hh_pi _ _ (M+2)) (hQ.fused_pi 0 (M+2)) (hQ.fused_pi 1 (M+2+1))) hk,
    Bax.shiftD_phase (Bax.quot_shift (Bax.sgn_sq L _) (Bax.hh_pi _ _ (M+2)) (hQ.fused_pi 0 (M+2)) (hQ.fused_pi 1 (M+2+1))) hk]
  rfl

#print axioms der_rate_plane_all

end XXZ.AnnalsGibbs.TBA.Bridge.Steps.CompactPass
end
