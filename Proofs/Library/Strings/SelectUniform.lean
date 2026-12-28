import StringsIX.SelectTranslated
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! At an endpoint the scalar kernel extends continuously for all
observation points. Compactness of a closed disk upgrades this to
Lᵖ continuity without evaluating Lᵖ classes at individual points. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set
open scoped Topology
set_option maxHeartbeats 1750000


open Metric
open scoped ENNReal
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {R : ℝ}

theorem uniform_window {A : Type} [TopologicalSpace A] {a : A}
    {F : A → Lp ℝ p (window R)} {G : A → ℂ → ℝ}
    (h : ∀ x, ⇑(F x) =ᵐ[window R] G x)
    (hc : ∀ y : ℂ, ContinuousAt (Function.uncurry G) (a,y)) :
    ContinuousAt F a := by
  have : IsFiniteMeasure (window R) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  let D : ℝ →L[ℝ] Lp ℝ p (window R) := Lp.constL p (window R) ℝ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨η,hη,hb⟩ := Metric.continuousAt_iff.mp (D.continuous.continuousAt (x:=0)) ε hε
  let δ := η/2
  have hδ : 0 < δ := half_pos hη
  have hd : ‖D δ‖ < ε := by
    have hh : dist δ 0 < η := by rw [dist_zero_right,Real.norm_of_nonneg hδ.le]; exact half_lt_self hη
    simpa only [map_zero,dist_zero_right] using hb hh
  have ht : ∀ᶠ x in 𝓝 a, ∀ y ∈ closedBall (0:ℂ) R, ‖G x y - G a y‖ < δ := by
    apply (isCompact_closedBall (0:ℂ) R).eventually_forall_of_forall_eventually
    intro y _
    have hv : ContinuousAt (fun q : A × ℂ => ‖G q.1 q.2 - G a q.2‖) (a,y) :=
      ((hc y).sub ((hc y).comp (x := (a,y)) (f:=fun t : A × ℂ => (a,t.2))
        (continuousAt_const.prodMk continuous_snd.continuousAt))).norm
    exact hv.eventually (gt_mem_nhds (by simpa using hδ))
  filter_upwards [ht] with x hx
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (Lp.norm_le_norm_of_ae_le ?_) hd
  have hm : ∀ᵐ y ∂window R, y ∈ closedBall (0:ℂ) R := ae_restrict_mem measurableSet_closedBall
  have he : ⇑(D δ) =ᵐ[window R] fun _ => δ := Lp.coeFn_const p (window R) δ
  filter_upwards [hm,he,(Lp.coeFn_sub (F x) (F a)).trans ((h x).sub (h a))] with y hy he' hs
  rw [he',hs,Pi.sub_apply,Real.norm_of_nonneg hδ.le]
  exact (hx y hy).le

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.uniform_window
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
