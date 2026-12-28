import StringsIX.SelectWeak
import Mathlib.Topology.ContinuousMap.Compact

/-! The same limit holds if a joint continuous parameter varies.
In the application the parameter is a translation of the observation point. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set
open scoped Topology
set_option maxHeartbeats 1000000

variable {X E : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [MeasurableSpace X] [BorelSpace X] [CompleteSpace E]
  {μ : ℕ → FiniteMeasure X} {ν : FiniteMeasure X}


variable {A : Type} [TopologicalSpace A] {u : ℕ → A} {a : A}

theorem moving_kernel_limit (hw : Tendsto μ atTop (𝓝 ν)) (hu : Tendsto u atTop (𝓝 a))
    (F : A → X → E) (hF : Continuous (Function.uncurry F)) :
    Tendsto (fun n => ∫ x, F (u n) x ∂(μ n : Measure X)) atTop
      (𝓝 (∫ x, F a x ∂(ν : Measure X))) := by
  let G : C(A × X,E) := ⟨Function.uncurry F,hF⟩
  let H : C(A,C(X,E)) := G.curry
  have hh : Tendsto (fun n => H (u n)) atTop (𝓝 (H a)) :=
    (H.continuous.tendsto a).comp hu
  have ht := (tendsto_iff_dist_tendsto_zero.mp hh).mul (mass_limit hw)
  have hs := tendsto_iff_dist_tendsto_zero.mp (kernel_limit hw (H a).continuous)
  have hb := ht.add hs
  rw [zero_mul,zero_add] at hb
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ => dist_nonneg) fun n => ?_
  refine (dist_triangle _ (∫ x, H a x ∂(μ n : Measure X)) _).trans ?_
  refine add_le_add ?_ (le_refl _)
  apply approximation_error (μ n) (H (u n)).continuous (H a).continuous
  intro x
  rw [← dist_eq_norm]
  exact ContinuousMap.dist_apply_le_dist x

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.moving_kernel_limit
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
