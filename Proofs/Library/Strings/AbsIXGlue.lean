/-
Copyright 2026 Arthur Freitas Ramos
Licensed under the Apache License, Version 2.0.
License and provenance in checks/StringsIX/AbsIX.md.
Adapted from almost-schur/AlmostSchur at
github.com/Arthur742Ramos/lean-poincare-formalization-plan
commit ecea5074de52f270329db77f0278f743a7acd795.
Changes for Lean 4.36.0 include imports, namespace, options and
declaration checks. The weak derivative assumptions are unchanged.
-/
import StringsIX.AbsIXKernel
import Mathlib.Topology.Compactness.Lindelof

/-! WeakKernelGluing.lean. A countable cover suffices to identify
the local constants outside a single null set. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Absolute
open Filter Set MeasureTheory Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 480000

open scoped ContDiff

/-- Local AE constants glue on a preconnected Lindelöf set. The local neighborhoods
are ambient open sets; neither measurability nor regularity of `u` is needed. -/
theorem ae_eq_const_on_of_locally_ae_eq_const
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {β : Type*} [Nonempty β] {μ : Measure X} [μ.IsOpenPosMeasure]
    {S : Set X} (hS : IsPreconnected S) (hL : IsLindelof S) {u : X → β}
    (hloc : ∀ x ∈ S, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∃ c : β, u =ᵐ[μ.restrict V] (fun _ => c)) :
    ∃ c : β, u =ᵐ[μ.restrict S] (fun _ => c) := by
  classical
  choose V hV hx c hc using (fun x : S => hloc x x.property)
  have hcompat (x y : S) (hy : (y : X) ∈ V x) : c y = c x := by
    have hpos : μ (V x ∩ V y) ≠ 0 :=
      ne_of_gt ((hV x).inter (hV y) |>.measure_pos μ ⟨y, hy, hx y⟩)
    have hcx := ae_restrict_of_ae_restrict_of_subset
      (show V x ∩ V y ⊆ V x from inter_subset_left) (hc x)
    have hcy := ae_restrict_of_ae_restrict_of_subset
      (show V x ∩ V y ⊆ V y from inter_subset_right) (hc y)
    obtain ⟨z, _, hz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos (hcx.and hcy)
    exact hz.2.symm.trans hz.1
  have hconstant : IsLocallyConstant c := by
    apply (IsLocallyConstant.iff_eventually_eq c).2
    intro x
    have hn : ∀ᶠ y : S in 𝓝 x, (y : X) ∈ V x :=
      ((hV x).preimage continuous_subtype_val).mem_nhds (hx x)
    exact hn.mono fun y hy => hcompat x y hy
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  obtain ⟨k, hk⟩ := hconstant.exists_eq_const
  have hcover : S ⊆ ⋃ x : S, V x := by
    intro x hxS
    exact mem_iUnion.mpr ⟨⟨x, hxS⟩, hx ⟨x, hxS⟩⟩
  obtain ⟨t, ht, htcov⟩ := hL.elim_countable_subcover V hV hcover
  refine ⟨k, ae_restrict_of_ae_restrict_of_subset htcov ?_⟩
  apply (ae_restrict_biUnion_iff V ht (fun x => u x = k)).2
  intro x _
  have hck : c x = k := congrFun hk x
  exact (hc x).mono fun y hy => hy.trans hck

/-- Zero weak directional derivatives imply AE constancy on an open preconnected
Euclidean domain. The original function is only locally integrable. -/
theorem ae_eq_const_on_of_weakDeriv_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : Set E} (hU : IsOpen U) (hconn : IsPreconnected U) {u : E → ℝ}
    (hu : LocallyIntegrableOn u U volume)
    (hweak : ∀ (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U → ∀ v : E, ∫ y, u y * fderiv ℝ φ y v = 0) :
    ∃ c : ℝ, u =ᵐ[volume.restrict U] (fun _ => c) := by
  apply ae_eq_const_on_of_locally_ae_eq_const hconn IsLindelof.of_coe
  intro x hxU
  obtain ⟨d, hd, hdx⟩ := Metric.isOpen_iff.mp hU x hxU
  have hclosed : closedBall x (d / 2) ⊆ U :=
    (closedBall_subset_ball (by linarith : d / 2 < d)).trans hdx
  refine ⟨ball x (d / 4), isOpen_ball, mem_ball_self (by positivity), ?_⟩
  exact ae_eq_const_on_ball_of_weakDeriv_eq_zero hu hweak hclosed
    (by positivity) (by linarith)

#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.ae_eq_const_on_of_locally_ae_eq_const
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.ae_eq_const_on_of_weakDeriv_eq_zero
end XXZ.StringsIX.Resonance.Opp.Absolute
end
