import AFUBound
import AFRUTwistAxis
import AFUEnds
import AFURateAxis
import Bridge.StepsRateAxis
import Bridge.StepsLocalLimit
/-! Joint compact boundary and inverse-temperature estimate in Proposition 3.8, adapted from Bridge/StepsRateAxis.lean. -/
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
open Gibbs.Bond (liftVector lift_unit pressure)
open Q.Generic (spinBasis)
open StringsIX.Resonance.Opp (Aux)
open StringsIX.Resonance.Opp.General (scale)
open AxPass (localF passR derR ringR lOpen rOpen Reg dRat dSin)

variable (per : Bool) (β : ℝ) {ε : ℝ} (hε : 0 < ε) {K : Set ℂ} (hK : IsCompact K)

section Isotropic
variable (hKU : K ⊆ offLines 1 {0})

include hε hK hKU in
theorem rate_rat_of_ring_ends {T : Type} [Fintype T] (M : ℕ) (l r : T → Aux (M+1) × Aux (M+1)) (Y : ℝ) :
    ∃ (C : ℝ) (N : ℕ), ∀ a g : ℝ, (per = false → |a| ≤ β ∧ |g| ≤ β) → ∀ A : T → ℂ → ℂ → ℂ,
    (∀ ζ ∈ K, ∀ x, ‖A x (Twisted.Linear.start M ζ) 0‖ + ‖deriv (A x (Twisted.Linear.start M ζ)) 0‖ ≤ Y) →
    (∀ t, Reg {v : ℂ | v.re ≠ 0} (A t)) →
    (∀ {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m},
      (∀ L, JointZ per L (m L) 0 1 a g (V L) (f L)) →
      ∀ L i ζ y, ζ ∈ offLines 1 {0} → ζ+y ∈ offLines 1 {0} → ζ-y ∈ offLines 1 {0} →
      (ringR per (localF id (M+1) Complex.I (Twisted.Linear.start M ζ)) (fun t => A t (Twisted.Linear.start M ζ)) l r L
        (2*1*y)).mulVec (liftVector (spinBasis (V L) i)).ofLp =
      (factorRat per M L a g (f L i) 1 (ζ+y) * factorRat per M L a g (f L i) 0 (ζ-y) / denRat per M L a g ζ) •
        (liftVector (spinBasis (V L) i)).ofLp) → ∀ b : ℝ, |b| ≤ β → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m) (s : ℕ → ℝ)
      [∀ L, Nonempty (Sector L (m L))], ∀ L : ℕ, N ≤ L → (ε * L ≤ m L ∧ (m L:ℝ) ≤ (1-ε) * L) →
      (∀ L, JointZ per L (m L) 0 1 a g (V L) (f L)) →
      (HasDerivAt (pressure b 1) ((m L:ℝ)/L - 1/2) (s L)) →
      BoundAt L (gibbsD 1 per a g V b) 1 0 (fun L => (ends per a g).h id (fun _ => 1) Complex.I L)
        (fun L i => fusedT (ends per a g) id (fun _ => 1) 1 L (f L i)) (M+2) (fun L => (ends per a g).r * L)
        (fun L => dRat b (s L) (M+2)) K C := by
  have hU := offLines_open 1 (isClosed_singleton (x := (0:ℝ)))
  obtain ⟨C, L₀, hL₀, H₁⟩ := ring_ends (H := fun ζ => localF id (M+1) Complex.I (Twisted.Linear.start M ζ))
    (d := fun b w ζ => dRat b w (M+2) ζ) hK β 1 hε per l r one_ne_zero
    (fun ζ _ => AxPass.localF_smooth (fun _ => analyticAt_id) _ _ _) Y
    (fun ζ hζ => AxPass.local_rat M (hKU hζ))
    (fun Z => by
      apply from_box
      intro Ξ _ _ b z hb hz
      obtain ⟨C, hC⟩ := pass_isotropic_uniform (D := M+2) (by omega) hb hz hK hKU
      refine ⟨C, fun w ζ hζ L hL r i j => ?_⟩
      have hw := hC w
      have h1 := hw ζ hζ L hL r i j
      have h2 : (ζ - ((M+2:ℕ):ℂ)*Complex.I)/2 = Twisted.Linear.start M ζ :=
        (AxPass.pt_strip M ζ).trans (AxPass.lin_start M ζ).symm
      dsimp only at h1
      rw [h2] at h1
      exact h1)
  refine ⟨C, max 2 L₀, fun a g hends A hY ha hring b hβ m V f s _ L hLL h2 hF h4 ζ hζ => ?_⟩
  obtain ⟨hL2,h3⟩ := max_le_iff.mp hLL
  have h1 := levels_rat_at hF hL2
  simp only [reducedD_eq] at h1
  have hf := fun i => AxPass.factors_rat per M L a g ((hF L).analytic i)
  have hl : |if per then (0:ℝ) else a| ≤ β := by cases per; exact (hends rfl).1; simp only [ite_true, abs_zero]; exact (abs_nonneg b).trans hβ
  have hr : |if per then (0:ℝ) else g| ≤ β := by cases per; exact (hends rfl).2; simp only [ite_true, abs_zero]; exact (abs_nonneg b).trans hβ
  have h5 := H₁ _ _ (if per then a else 0) hl hr per (fun ζ t => A t (Twisted.Linear.start M ζ)) hY (fun ζ hζ t => (ha t).diff _ (AxPass.lin_ne M (hKU hζ))) b hβ L h3 (m L) h2.1 h2.2 (s L) h4 (spinBasis (V L)) (levelsD 1 per a g V L) h1 ζ hζ
    (fun i => factorRat per M L a g (f L i) 0) (fun i => factorRat per M L a g (f L i) 1) (denRat per M L a g)
    (fun i => ((hf i).left ζ (hKU hζ)).differentiableAt (hU.mem_nhds (hKU hζ)))
    (fun i => ((hf i).right ζ (hKU hζ)).differentiableAt (hU.mem_nhds (hKU hζ))) fun i => by
      filter_upwards [AxPass.near_both hU (hKU hζ)] with y hy
      exact hring hF L i ζ y (hKU hζ) hy.1 hy.2
  refine lint_le _ (le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h5)
  have e1 := (quot_wron_rat per M L a g (f L i) ζ).2 (scale per L)
  rw [ends_r per a g L, Complex.ofReal_natCast] at e1
  rw [(quot_wron_rat per M L a g (f L i) ζ).1, e1, ends_r per a g L, one_mul, prodRat_quot]
  rfl


#print axioms rate_rat_of_ring_ends
end Isotropic
section EasyAxis
variable {Δ : ℝ} (hΔ : 1 < Δ) (hKU : K ⊆ offLines (Real.arcosh Δ) {x | Real.sin x = 0})

include hε hK hKU in
theorem rate_sin_of_ring_ends {T : Type} [Fintype T] (M : ℕ) (l r : T → Aux (M+1) × Aux (M+1)) (Y : ℝ) :
    ∃ (C : ℝ) (N : ℕ), ∀ a g : ℝ, (per = false → |a| ≤ β ∧ |g| ≤ β) → ∀ A : T → ℂ → ℂ → ℂ,
    (∀ ζ ∈ K, ∀ x, ‖A x ((SineEnds.mk (Real.arcosh Δ) a g).start M ζ) 0‖ + ‖deriv (A x ((SineEnds.mk (Real.arcosh Δ) a g).start M ζ)) 0‖ ≤ Y) →
    (∀ x, Reg {v : ℂ | Real.sin (2*v.im) ≠ 0} (A x)) →
    (∀ {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m},
      (∀ L, JointZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L)) →
      ∀ L i ζ y, ζ ∈ offLines (Real.arcosh Δ) {x | Real.sin x = 0} →
      ζ+y ∈ offLines (Real.arcosh Δ) {x | Real.sin x = 0} → ζ-y ∈ offLines (Real.arcosh Δ) {x | Real.sin x = 0} →
      (ringR per (localF Complex.sinh (M+1) (Real.arcosh Δ:ℂ) ((SineEnds.mk (Real.arcosh Δ) a g).start M ζ))
        (fun x => A x ((SineEnds.mk (Real.arcosh Δ) a g).start M ζ)) l r L (2*(-Complex.I)*y)).mulVec
          (liftVector (spinBasis (V L) i)).ofLp =
      (factorSin per M L (Real.arcosh Δ) a g (f L i) 1 (ζ+y) * factorSin per M L (Real.arcosh Δ) a g (f L i) 0 (ζ-y) /
        denSin per M L (Real.arcosh Δ) a g ζ) • (liftVector (spinBasis (V L) i)).ofLp) → ∀ b : ℝ, |b| ≤ β → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m) (s : ℕ → ℝ)
      [∀ L, Nonempty (Sector L (m L))], ∀ L : ℕ, N ≤ L → (ε * L ≤ m L ∧ (m L:ℝ) ≤ (1-ε) * L) →
      (∀ L, JointZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L)) →
      (HasDerivAt (pressure b Δ) ((m L:ℝ)/L - 1/2) (s L)) →
      BoundAt L (gibbsD Δ per a g V b) (Real.arcosh Δ) 0
        (fun L => (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L)
        (fun L i => fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f L i)) (M+2) (fun L => (ends per a g).r * L)
        (fun L => dSin hΔ b (s L) (M+2)) K C := by
  have ht := Real.arcosh_pos hΔ
  have hU := offLines_open (Real.arcosh Δ) closed_sin
  obtain ⟨C, L₀, hL₀, H₁⟩ := ring_ends
    (H := fun ζ => localF Complex.sinh (M+1) (Real.arcosh Δ:ℂ) ((SineEnds.mk (Real.arcosh Δ) 0 0).start M ζ))
    (d := fun b w ζ => Complex.I * dSin hΔ b w (M+2) ζ)
    hK β Δ hε per l r (neg_ne_zero.mpr Complex.I_ne_zero)
    (fun ζ _ => AxPass.localF_smooth (fun _ => by fun_prop) _ _ _) Y
    (fun ζ hζ => AxPass.local_sin 0 0 M (hKU hζ))
    (fun Z => by apply from_box; exact fun hb hz => pass_sinh_compact hΔ M 0 0 hb hz hK hKU)
  refine ⟨C, max 2 L₀, fun a g hends A hY ha hring b hβ m V f s _ L hLL h2 hF h4 ζ hζ => ?_⟩
  obtain ⟨hL2,h3⟩ := max_le_iff.mp hLL
  have h1 := levels_easyAxis ht hF hL2
  rw [Real.cosh_arcosh hΔ.le] at h1
  simp only [reducedD_eq] at h1
  have hf := fun i => AxPass.factors_sin per M L (Real.arcosh Δ) a g ((hF L).analytic i)
  have hl : |if per then (0:ℝ) else a| ≤ β := by cases per; exact (hends rfl).1; simp only [ite_true, abs_zero]; exact (abs_nonneg b).trans hβ
  have hr : |if per then (0:ℝ) else g| ≤ β := by cases per; exact (hends rfl).2; simp only [ite_true, abs_zero]; exact (abs_nonneg b).trans hβ
  have h5 := H₁ _ _ (if per then a else 0) hl hr per (fun ζ x => A x ((SineEnds.mk (Real.arcosh Δ) a g).start M ζ)) hY (fun ζ hζ x => (ha x).diff _ (AxPass.sin_ne a g M (hKU hζ))) b hβ L h3 (m L) h2.1 h2.2 (s L) h4 (spinBasis (V L)) (levelsD Δ per a g V L) h1 ζ hζ
    (fun i => factorSin per M L (Real.arcosh Δ) a g (f L i) 0) (fun i => factorSin per M L (Real.arcosh Δ) a g (f L i) 1)
    (denSin per M L (Real.arcosh Δ) a g)
    (fun i => ((hf i).left ζ (hKU hζ)).differentiableAt (hU.mem_nhds (hKU hζ)))
    (fun i => ((hf i).right ζ (hKU hζ)).differentiableAt (hU.mem_nhds (hKU hζ))) fun i => by
      filter_upwards [AxPass.near_both hU (hKU hζ)] with y hy
      exact hring hF L i ζ y (hKU hζ) hy.1 hy.2
  refine lint_le _ (le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h5)
  have e1 := (quot_wron_sin per M L (Real.arcosh Δ) a g (f L i) ζ).2 (scale per L)
  rw [ends_r per a g L, Complex.ofReal_natCast] at e1
  rw [(quot_wron_sin per M L (Real.arcosh Δ) a g (f L i) ζ).1, e1, ends_r per a g L, prodSin_quot,
    show -Complex.I * (Complex.I * dSin hΔ b (s L) (M+2) ζ) = dSin hΔ b (s L) (M+2) ζ by
      linear_combination (-dSin hΔ b (s L) (M+2) ζ) * Complex.I_mul_I]
  rfl


#print axioms rate_sin_of_ring_ends
end EasyAxis

end XXZ.AnnalsGibbs.TBA.Bridge.Steps.CompactPass
end
