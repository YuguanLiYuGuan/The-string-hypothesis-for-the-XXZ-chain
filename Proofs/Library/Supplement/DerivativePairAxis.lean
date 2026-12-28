import Bridge.StepsNormDerAxis
import Bridge.StepsNormDerPlane
import AFNRow
import AFNRing
import AFNWeights

set_option maxHeartbeats 1150000
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff lifted)
open Inversion.Reorder.Fusion
open Inversion.Reorder (op norm_op State)
open Gibbs.Bond (liftVector lift_unit)
open Q.Generic (spinBasis)
open StringsIX.Resonance.Opp (Aux)
open StringsIX.Resonance.Opp.General (scale scale_cast)
open AxPass (localF scalarF passR ringR ringCost lOpen rOpen)

namespace CompactSplit

theorem rat_of_ring (per : Bool) {T : Type} [Fintype T] (M : ℕ) (l r : T → Aux (M+1) × Aux (M+1))
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines 1 {0}) {W : ℝ} (hW : 0 ≤ W) :
    ∃ C : ℝ, ∀ (a g : ℝ) {A : T → ℂ → ℂ → ℂ},
    (∀ ζ ∈ K, ∀ i, ‖A i (Twisted.Linear.start M ζ) 0‖ + ‖deriv (A i (Twisted.Linear.start M ζ)) 0‖ ≤ W) →
    (∀ t, AxPass.Reg {v : ℂ | v.re ≠ 0} (A t)) →
    (∀ L (x : Σ F : Fam per 0 1 a g, Sector L (F.m L)) ζ y, ζ ∈ offLines 1 {0} → ζ+y ∈ offLines 1 {0} →
      ζ-y ∈ offLines 1 {0} → (ringR per (localF id (M+1) Complex.I (Twisted.Linear.start M ζ))
        (fun t => A t (Twisted.Linear.start M ζ)) l r L (2*1*y)).mulVec (liftVector (spinBasis (x.1.V L) x.2)).ofLp =
      (factorRat per M L a g (x.1.f L x.2) 1 (ζ+y) * factorRat per M L a g (x.1.f L x.2) 0 (ζ-y) / denRat per M L a g ζ) •
        (liftVector (spinBasis (x.1.V L) x.2)).ofLp) →
    ∀ ζ ∈ K, ∀ L (x : Σ F : Fam per 0 1 a g, Sector L (F.m L)),
    ‖prodRat per M L a g (x.1.f L x.2) ζ‖ ≤ C ∧
    ‖StringsIX.SplitIX.difference (scale per L) (factorRat per M L a g (x.1.f L x.2) 0)
      (factorRat per M L a g (x.1.f L x.2) 1) (denRat per M L a g) ζ‖ ≤ C := by
  have hU := offLines_open 1 (isClosed_singleton (x := (0:ℝ)))
  obtain ⟨C,H⟩ := ring_bounds (W := {v : ℂ | v.re ≠ 0}) (v := Twisted.Linear.start M) (φ := id) (M := M+1) (η := Complex.I) (c := 1)
    per l r hU one_ne_zero (fun _ => analyticAt_id) (isOpen_ne_fun Complex.continuous_re continuous_const)
    (AxPass.lin_differentiable M).continuous (fun ζ hζ => AxPass.lin_ne M hζ) (fun u hu => AxPass.scalar_rat_ne (M+1) hu)
    (fun ζ hζ => (AxPass.laws_rat (AxPass.lin_ne M hζ) M).smooth) (fun ζ₀ h0 => AxPass.local_rat M h0) hK hKU hW
  refine ⟨C,fun a g A hb ha hring ζ hζ L x => ?_⟩
  rw [prodRat_quot]
  refine H (Ω:=fun L => Σ F : Fam per 0 1 a g, Sector L (F.m L))
    (A₀:=fun L x => factorRat per M L a g (x.1.f L x.2) 0)
    (A₁:=fun L x => factorRat per M L a g (x.1.f L x.2) 1)
    (D:=fun L => denRat per M L a g) ha hb
    (fun L x => liftVector (spinBasis (x.1.V L) x.2)) (fun L x => lift_unit _ _)
    (fun L x => (AxPass.factors_rat per M L a g ((x.1.fixed L).joint.analytic x.2)).left)
    (fun L x => (AxPass.factors_rat per M L a g ((x.1.fixed L).joint.analytic x.2)).right) ?_ ζ hζ L x
  intro w hw n i
  filter_upwards [AxPass.near_both hU hw] with y hy
  exact hring n i w y hw hy.1 hy.2

theorem rat_pair (per : Bool) (β : ℝ) (M : ℕ)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines 1 {0}) :
    ∃ C : ℝ, ∀ a g : ℝ, Allowed per β a g → ∀ ζ ∈ K, ∀ L
    (x : Σ F : Fam per 0 1 a g, Sector L (F.m L)),
    ‖prodRat per M L a g (x.1.f L x.2) ζ‖ ≤ C ∧
    ‖StringsIX.SplitIX.difference (scale per L) (factorRat per M L a g (x.1.f L x.2) 0)
      (factorRat per M L a g (x.1.f L x.2) 1) (denRat per M L a g) ζ‖ ≤ C := by
  have e1 (ζ y : ℂ) : Twisted.Linear.start M ζ + 2*1*y/4 = Twisted.Linear.start M (ζ+y) := by
    unfold Twisted.Linear.start; ring
  have e0 (ζ y : ℂ) : Twisted.Linear.start M ζ - 2*1*y/4 = Twisted.Linear.start M (ζ-y) := by
    unfold Twisted.Linear.start; ring
  cases per
  · let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let X := K × (Set.Icc (-β) β) × (Set.Icc (-β) β)
    obtain ⟨W,hW,H⟩ := EndWeights.rat_bound
      (a:=fun p : X => p.2.1) (g:=fun p : X => p.2.2)
      (V:=fun p : X => Twisted.Linear.start M p.1)
      (by unfold X; fun_prop) (by unfold X; fun_prop)
      ((AxPass.lin_differentiable M).continuous.comp (continuous_subtype_val.comp continuous_fst))
      (fun p => AxPass.lin_ne M (hKU p.1.2)) (M+1)
    obtain ⟨C,hC⟩ := rat_of_ring false M lOpen rOpen hK hKU hW
    refine ⟨C,fun a g hag => hC a g ?_ (AxPass.reg_ratEnds (RatEnds.mk a g) (M+1)) ?_⟩
    · exact fun ζ hz i => H (⟨ζ,hz⟩,⟨a,abs_le.mp (hag rfl).1⟩,⟨g,abs_le.mp (hag rfl).2⟩) i
    intro L x ζ y h2 h1 h0
    have hS := AxPass.ring_ratEnds (RatEnds.mk a g) (M := M+1) (L := L) (AxPass.lin_ne M h2) (s := 2*1*y)
      (by rw [e0]; exact AxPass.lin_ne M h0)
    rw [e1, e0] at hS
    have hB := (JointZ.rat fun L => (x.1.fixed L).joint).1
    exact AxPass.product_action hS ((RatEnds.mk a g).fused_action hB L x.2 (AxPass.lin_ne M h1) 1 (M+1))
      ((RatEnds.mk a g).fused_action hB L x.2 (AxPass.lin_ne M h0) 0 (M+1))
  · obtain ⟨W,hW,H⟩ := EndWeights.per_bound (M+1)
    obtain ⟨C,hC⟩ := rat_of_ring true M (fun i => (i,i)) (fun i => (i,i)) hK hKU hW
    refine ⟨C,fun a g _ => hC a g (fun ζ _ i => H a _ i) (AxPass.reg_aPer (M+1) a) ?_⟩
    intro L x ζ y h2 h1 h0
    have hS := AxPass.ring_linear (M+1) a L (Twisted.Linear.start M ζ) (2*1*y)
    rw [e1, e0] at hS
    have hB := (JointZ.lin (fun L => (x.1.fixed L).joint) L x.2).1
    exact AxPass.product_action hS (Twisted.Linear.fused_eigen (AxPass.lin_ne M h1) hB 1 (M+1))
      (Twisted.Linear.fused_eigen (AxPass.lin_ne M h0) hB 0 (M+1))

#print axioms rat_of_ring
#print axioms rat_pair

theorem sin_of_ring (per : Bool) {t : ℝ} {T : Type} [Fintype T] (M : ℕ) (l r : T → Aux (M+1) × Aux (M+1))
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines t {x | Real.sin x = 0}) {W : ℝ} (hW : 0 ≤ W) :
    ∃ C : ℝ, ∀ (a g : ℝ) {A : T → ℂ → ℂ → ℂ},
    (∀ ζ ∈ K, ∀ i, ‖A i ((SineEnds.mk t 0 0).start M ζ) 0‖ + ‖deriv (A i ((SineEnds.mk t 0 0).start M ζ)) 0‖ ≤ W) →
    (∀ s, AxPass.Reg {v : ℂ | Real.sin (2*v.im) ≠ 0} (A s)) →
    (∀ L (x : Σ F : Fam per Complex.I t a g, Sector L (F.m L)) ζ y, ζ ∈ offLines t {x | Real.sin x = 0} →
      ζ+y ∈ offLines t {x | Real.sin x = 0} → ζ-y ∈ offLines t {x | Real.sin x = 0} →
      (ringR per (localF Complex.sinh (M+1) (t:ℂ) ((SineEnds.mk t a g).start M ζ))
        (fun s => A s ((SineEnds.mk t a g).start M ζ)) l r L (2*(-Complex.I)*y)).mulVec
          (liftVector (spinBasis (x.1.V L) x.2)).ofLp =
      (factorSin per M L t a g (x.1.f L x.2) 1 (ζ+y) * factorSin per M L t a g (x.1.f L x.2) 0 (ζ-y) / denSin per M L t a g ζ) •
        (liftVector (spinBasis (x.1.V L) x.2)).ofLp) →
    ∀ ζ ∈ K, ∀ L (x : Σ F : Fam per Complex.I t a g, Sector L (F.m L)),
    ‖prodSin per M L t a g (x.1.f L x.2) ζ‖ ≤ C ∧
    ‖StringsIX.SplitIX.difference (scale per L) (factorSin per M L t a g (x.1.f L x.2) 0)
      (factorSin per M L t a g (x.1.f L x.2) 1) (denSin per M L t a g) ζ‖ ≤ C := by
  have hU := offLines_open t closed_sin
  obtain ⟨C,H⟩ := ring_bounds (W := {v : ℂ | Real.sin (2*v.im) ≠ 0}) (v := (SineEnds.mk t 0 0).start M) (φ := Complex.sinh) (M := M+1)
    (η := (t:ℂ)) (c := -Complex.I) per l r hU (neg_ne_zero.mpr Complex.I_ne_zero) (fun _ => by fun_prop)
    (isOpen_ne_fun (Real.continuous_sin.comp (continuous_const.mul Complex.continuous_im)) continuous_const)
    (AxPass.sin_differentiable t 0 0 M).continuous (fun ζ hζ => AxPass.sin_ne 0 0 M hζ)
    (fun u hu => AxPass.scalar_sin_ne (M+1) t hu)
    (fun ζ hζ => by
      obtain ⟨B, K, δ, h⟩ := AxPass.sine_bulk M hζ.1 (domain_trig t hζ).1 0 0 0
      rw [AxPass.sin_start]; exact h.laws.smooth)
    (fun ζ₀ h0 => AxPass.local_sin 0 0 M h0) hK hKU hW
  refine ⟨C,fun a g A hb ha hring ζ hζ L x => ?_⟩
  rw [prodSin_quot]
  refine H (Ω:=fun L => Σ F : Fam per Complex.I t a g, Sector L (F.m L))
    (A₀:=fun L x => factorSin per M L t a g (x.1.f L x.2) 0)
    (A₁:=fun L x => factorSin per M L t a g (x.1.f L x.2) 1)
    (D:=fun L => denSin per M L t a g) ha hb
    (fun L x => liftVector (spinBasis (x.1.V L) x.2)) (fun L x => lift_unit _ _)
    (fun L x => (AxPass.factors_sin per M L t a g ((x.1.fixed L).joint.analytic x.2)).left)
    (fun L x => (AxPass.factors_sin per M L t a g ((x.1.fixed L).joint.analytic x.2)).right) ?_ ζ hζ L x
  intro w hw n i
  filter_upwards [AxPass.near_both hU hw] with y hy
  exact hring n i w y hw hy.1 hy.2

theorem sin_pair (per : Bool) (β : ℝ) {t : ℝ} (ht : 0 < t) (M : ℕ)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines t {x | Real.sin x = 0}) :
    ∃ C : ℝ, ∀ a g : ℝ, Allowed per β a g → ∀ ζ ∈ K, ∀ L
    (x : Σ F : Fam per Complex.I t a g, Sector L (F.m L)),
    ‖prodSin per M L t a g (x.1.f L x.2) ζ‖ ≤ C ∧
    ‖StringsIX.SplitIX.difference (scale per L) (factorSin per M L t a g (x.1.f L x.2) 0)
      (factorSin per M L t a g (x.1.f L x.2) 1) (denSin per M L t a g) ζ‖ ≤ C := by
  have e1 (ζ y : ℂ) : (SineEnds.mk t 0 0).start M ζ + 2*(-Complex.I)*y/4 = (SineEnds.mk t 0 0).start M (ζ+y) := by
    unfold SineEnds.start; ring
  have e0 (ζ y : ℂ) : (SineEnds.mk t 0 0).start M ζ - 2*(-Complex.I)*y/4 = (SineEnds.mk t 0 0).start M (ζ-y) := by
    unfold SineEnds.start; ring
  cases per
  · let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let X := K × (Set.Icc (-β) β) × (Set.Icc (-β) β)
    obtain ⟨W,hW,H⟩ := EndWeights.sine_bound ht
      (a:=fun p : X => p.2.1) (g:=fun p : X => p.2.2)
      (V:=fun p : X => (SineEnds.mk t 0 0).start M p.1)
      (by unfold X; fun_prop) (by unfold X; fun_prop)
      ((AxPass.sin_differentiable t 0 0 M).continuous.comp (continuous_subtype_val.comp continuous_fst))
      (fun p => AxPass.sin_ne 0 0 M (hKU p.1.2)) (M+1)
    obtain ⟨C,hC⟩ := sin_of_ring false (t:=t) M lOpen rOpen hK hKU hW
    refine ⟨C,fun a g hag => hC a g ?_ (AxPass.reg_sineEnds (SineEnds.mk t a g) ht (M+1)) ?_⟩
    · exact fun ζ hz i => H (⟨ζ,hz⟩,⟨a,abs_le.mp (hag rfl).1⟩,⟨g,abs_le.mp (hag rfl).2⟩) i
    intro L x ζ y h2 h1 h0
    have hS := AxPass.ring_sineEnds (SineEnds.mk t a g) (M := M+1) (L := L) ht (AxPass.sin_ne 0 0 M h2) (s := 2*(-Complex.I)*y)
      (by rw [e0]; exact Inversion.Reorder.Sine.sin_half (AxPass.sin_ne 0 0 M h0))
    rw [e1,e0] at hS
    have hB := (JointZ.sine ht fun L => (x.1.fixed L).joint).1
    exact AxPass.product_action hS ((SineEnds.mk t a g).fused_action hB L x.2 (AxPass.sin_ne 0 0 M h1) 1 (M+1))
      ((SineEnds.mk t a g).fused_action hB L x.2 (AxPass.sin_ne 0 0 M h0) 0 (M+1))
  · obtain ⟨W,hW,H⟩ := EndWeights.per_bound (M+1)
    obtain ⟨C,hC⟩ := sin_of_ring true (t:=t) M (fun i => (i,i)) (fun i => (i,i)) hK hKU hW
    refine ⟨C,fun a g _ => hC a g (fun ζ _ i => H a _ i) (AxPass.reg_aPer (M+1) a) ?_⟩
    intro L x ζ y h2 h1 h0
    have hS := AxPass.ring_trig (M+1) a L t ((SineEnds.mk t 0 0).start M ζ) (2*(-Complex.I)*y)
    rw [e1, e0, AxPass.trig_start, AxPass.trig_start, AxPass.trig_start] at hS
    have hB := ((JointZ.trig ht fun L => (x.1.fixed L).joint).1 L x.2).1
    exact AxPass.product_action hS (Twisted.Trig.fused_eigen (AxPass.trig_ne M h1) hB 1 (M+1))
      (Twisted.Trig.fused_eigen (AxPass.trig_ne M h0) hB 0 (M+1))

#print axioms sin_of_ring
#print axioms sin_pair
end CompactSplit
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
