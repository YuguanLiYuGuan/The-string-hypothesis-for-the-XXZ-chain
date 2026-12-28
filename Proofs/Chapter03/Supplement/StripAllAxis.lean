import AFUBound
import AFRUTwistAxis
import AFUEndsAxis
import AFNWeights
import Bridge.StepsRateAxis
import Bridge.StepsLocalLimit
/-! Joint compact β and boundary estimate in Proposition 3.8, adapted from Bridge/StepsRateAxis.lean. -/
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
theorem der_rate_isotropic_all {D : ℕ} (hD : 2 ≤ D) :
    ∃ (C : ℝ) (N : ℕ), ∀ a g : ℝ, (per = false → |a| ≤ β ∧ |g| ≤ β) → ∀ b : ℝ, |b| ≤ β → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m) (s : ℕ → ℝ)
      [∀ L, Nonempty (Sector L (m L))], ∀ L : ℕ, N ≤ L → (ε * L ≤ m L ∧ (m L:ℝ) ≤ (1-ε) * L) →
      (∀ L, JointZ per L (m L) 0 1 a g (V L) (f L)) →
      (HasDerivAt (pressure b 1) ((m L:ℝ)/L - 1/2) (s L)) →
      BoundAt L (gibbsD 1 per a g V b) 1 0 (fun L => (ends per a g).h id (fun _ => 1) Complex.I L)
        (fun L i => fusedT (ends per a g) id (fun _ => 1) 1 L (f L i)) D (fun L => (ends per a g).r * L)
        (fun L => dRat b (s L) D) K C := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let w (z : (K × Set.Icc (-β) β × Set.Icc (-β) β)) := Twisted.Linear.start M z.1
  have hw : Continuous w := by unfold w; exact (AxPass.lin_differentiable M).continuous.comp (by fun_prop)
  let p (z : (K × Set.Icc (-β) β × Set.Icc (-β) β)) : ℝ := z.2.1
  let q (z : (K × Set.Icc (-β) β × Set.Icc (-β) β)) : ℝ := z.2.2
  have hp₁ : Continuous p := by unfold p; fun_prop
  have hq₁ : Continuous q := by unfold q; fun_prop
  cases per
  · obtain ⟨Y, -, hY⟩ := EndWeights.rat_bound hp₁ hq₁ hw
      (fun z => AxPass.lin_ne M (hKU z.1.2)) (M+1)
    obtain ⟨C, N, hC⟩ := rate_rat_of_ring_ends false β hε hK hKU M lOpen rOpen Y
    refine ⟨C, N, fun a g hab => ?_⟩
    let a' : Set.Icc (-β) β := ⟨a, abs_le.mp (hab rfl).1⟩
    let g' : Set.Icc (-β) β := ⟨g, abs_le.mp (hab rfl).2⟩
    have hy := fun (ζ : ℂ) (hζ : ζ ∈ K) => hY (⟨ζ,hζ⟩,a',g')
    have e1 (ζ y : ℂ) : Twisted.Linear.start M ζ + 2*1*y/4 = Twisted.Linear.start M (ζ+y) := by
      unfold Twisted.Linear.start; ring
    have e0 (ζ y : ℂ) : Twisted.Linear.start M ζ - 2*1*y/4 = Twisted.Linear.start M (ζ-y) := by
      unfold Twisted.Linear.start; ring
    refine hC a g hab _ ?_ (AxPass.reg_ratEnds (RatEnds.mk a g) (M+1))
      fun hF L i ζ y h2 h1 h0 => ?_
    · exact hy
    have hS := AxPass.ring_ratEnds (RatEnds.mk a g) (M := M+1) (L := L) (AxPass.lin_ne M h2) (s := 2*1*y)
      (by rw [e0]; exact AxPass.lin_ne M h0)
    rw [e1, e0] at hS
    exact AxPass.product_action hS ((RatEnds.mk a g).fused_action (JointZ.rat hF).1 L i (AxPass.lin_ne M h1) 1 (M+1))
      ((RatEnds.mk a g).fused_action (JointZ.rat hF).1 L i (AxPass.lin_ne M h0) 0 (M+1))
  · obtain ⟨Y, -, hY⟩ := EndWeights.per_bound (M+1)
    obtain ⟨C, N, hC⟩ := rate_rat_of_ring_ends true β hε hK hKU M (fun x => (x,x)) (fun x => (x,x)) Y
    refine ⟨C, N, fun a g hab => ?_⟩
    have e1 (ζ y : ℂ) : Twisted.Linear.start M ζ + 2*1*y/4 = Twisted.Linear.start M (ζ+y) := by
      unfold Twisted.Linear.start; ring
    have e0 (ζ y : ℂ) : Twisted.Linear.start M ζ - 2*1*y/4 = Twisted.Linear.start M (ζ-y) := by
      unfold Twisted.Linear.start; ring
    refine hC a g hab _ ?_ (AxPass.reg_aPer (M+1) a)
      fun hF L i ζ y h2 h1 h0 => ?_
    · exact (fun ζ _ x => hY a (Twisted.Linear.start M ζ) x)
    have hS := AxPass.ring_linear (M+1) a L (Twisted.Linear.start M ζ) (2*1*y)
    rw [e1, e0] at hS
    exact AxPass.product_action hS (Twisted.Linear.fused_eigen (AxPass.lin_ne M h1) (JointZ.lin hF L i).1 1 (M+1))
      (Twisted.Linear.fused_eigen (AxPass.lin_ne M h0) (JointZ.lin hF L i).1 0 (M+1))

#print axioms der_rate_isotropic_all
end Isotropic
section EasyAxis
variable {Δ : ℝ} (hΔ : 1 < Δ) (hKU : K ⊆ offLines (Real.arcosh Δ) {x | Real.sin x = 0})

include hε hK hKU in
theorem der_rate_easyAxis_all {D : ℕ} (hD : 2 ≤ D) :
    ∃ (C : ℝ) (N : ℕ), ∀ a g : ℝ, (per = false → |a| ≤ β ∧ |g| ≤ β) → ∀ b : ℝ, |b| ≤ β → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m) (s : ℕ → ℝ)
      [∀ L, Nonempty (Sector L (m L))], ∀ L : ℕ, N ≤ L → (ε * L ≤ m L ∧ (m L:ℝ) ≤ (1-ε) * L) →
      (∀ L, JointZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L)) →
      (HasDerivAt (pressure b Δ) ((m L:ℝ)/L - 1/2) (s L)) →
      BoundAt L (gibbsD Δ per a g V b) (Real.arcosh Δ) 0
        (fun L => (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L)
        (fun L i => fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f L i)) D (fun L => (ends per a g).r * L)
        (fun L => dSin hΔ b (s L) D) K C := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have ht := Real.arcosh_pos hΔ
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let w (z : (K × Set.Icc (-β) β × Set.Icc (-β) β)) := (SineEnds.mk (Real.arcosh Δ) 0 0).start M z.1
  have hw : Continuous w := by unfold w; exact (AxPass.sin_differentiable (Real.arcosh Δ) 0 0 M).continuous.comp (by fun_prop)
  let p (z : (K × Set.Icc (-β) β × Set.Icc (-β) β)) : ℝ := z.2.1
  let q (z : (K × Set.Icc (-β) β × Set.Icc (-β) β)) : ℝ := z.2.2
  have hp₁ : Continuous p := by unfold p; fun_prop
  have hq₁ : Continuous q := by unfold q; fun_prop
  cases per
  · obtain ⟨Y, -, hY⟩ := EndWeights.sine_bound ht hp₁ hq₁ hw
      (fun z => AxPass.sin_ne 0 0 M (hKU z.1.2)) (M+1)
    obtain ⟨C, N, hC⟩ := rate_sin_of_ring_ends false β hε hK hΔ hKU M lOpen rOpen Y
    refine ⟨C, N, fun a g hab => ?_⟩
    let a' : Set.Icc (-β) β := ⟨a, abs_le.mp (hab rfl).1⟩
    let g' : Set.Icc (-β) β := ⟨g, abs_le.mp (hab rfl).2⟩
    have hy := fun (ζ : ℂ) (hζ : ζ ∈ K) => hY (⟨ζ,hζ⟩,a',g')
    have e1 (ζ y : ℂ) : (SineEnds.mk (Real.arcosh Δ) a g).start M ζ + 2*(-Complex.I)*y/4 =
        (SineEnds.mk (Real.arcosh Δ) a g).start M (ζ+y) := by
      unfold SineEnds.start; ring
    have e0 (ζ y : ℂ) : (SineEnds.mk (Real.arcosh Δ) a g).start M ζ - 2*(-Complex.I)*y/4 =
        (SineEnds.mk (Real.arcosh Δ) a g).start M (ζ-y) := by
      unfold SineEnds.start; ring
    refine hC a g hab _ ?_ (AxPass.reg_sineEnds (SineEnds.mk (Real.arcosh Δ) a g) ht (M+1))
      fun hF L i ζ y h2 h1 h0 => ?_
    · exact hy
    have hS := AxPass.ring_sineEnds (SineEnds.mk (Real.arcosh Δ) a g) (M := M+1) (L := L) ht (AxPass.sin_ne a g M h2)
      (s := 2*(-Complex.I)*y) (by rw [e0]; exact Inversion.Reorder.Sine.sin_half (AxPass.sin_ne a g M h0))
    rw [e1, e0] at hS
    exact AxPass.product_action hS
      ((SineEnds.mk (Real.arcosh Δ) a g).fused_action (JointZ.sine ht hF).1 L i (AxPass.sin_ne a g M h1) 1 (M+1))
      ((SineEnds.mk (Real.arcosh Δ) a g).fused_action (JointZ.sine ht hF).1 L i (AxPass.sin_ne a g M h0) 0 (M+1))
  · obtain ⟨Y, -, hY⟩ := EndWeights.per_bound (M+1)
    obtain ⟨C, N, hC⟩ := rate_sin_of_ring_ends true β hε hK hΔ hKU M (fun x => (x,x)) (fun x => (x,x)) Y
    refine ⟨C, N, fun a g hab => ?_⟩
    have e1 (ζ y : ℂ) : (SineEnds.mk (Real.arcosh Δ) a g).start M ζ + 2*(-Complex.I)*y/4 =
        (SineEnds.mk (Real.arcosh Δ) a g).start M (ζ+y) := by
      unfold SineEnds.start; ring
    have e0 (ζ y : ℂ) : (SineEnds.mk (Real.arcosh Δ) a g).start M ζ - 2*(-Complex.I)*y/4 =
        (SineEnds.mk (Real.arcosh Δ) a g).start M (ζ-y) := by
      unfold SineEnds.start; ring
    refine hC a g hab _ ?_ (AxPass.reg_aPer (M+1) a)
      fun hF L i ζ y h2 h1 h0 => ?_
    · exact (fun ζ _ x => hY a ((SineEnds.mk (Real.arcosh Δ) 0 0).start M ζ) x)
    have hS := AxPass.ring_trig (M+1) a L (Real.arcosh Δ) ((SineEnds.mk (Real.arcosh Δ) a g).start M ζ) (2*(-Complex.I)*y)
    rw [e1, e0, AxPass.trig_start, AxPass.trig_start, AxPass.trig_start] at hS
    exact AxPass.product_action hS
      (Twisted.Trig.fused_eigen (AxPass.trig_ne M h1) ((JointZ.trig ht hF).1 L i).1 1 (M+1))
      (Twisted.Trig.fused_eigen (AxPass.trig_ne M h0) ((JointZ.trig ht hF).1 L i).1 0 (M+1))

#print axioms der_rate_easyAxis_all
end EasyAxis

end XXZ.AnnalsGibbs.TBA.Bridge.Steps.CompactPass
end
