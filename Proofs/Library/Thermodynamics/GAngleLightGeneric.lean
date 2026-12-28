import XXZ.PhaseFourGAngleLightProjection
import Mathlib.MeasureTheory.Group.AddCircle

/-! Step 70, step70_fusion.md §7.1.
Choose arbitrarily short secants at angles avoiding ties on both
sides. Only finitely many strict inequalities are required at the
reference angle. The two endpoints themselves may be tied there. -/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology
namespace XXZ.Step70.Angles.Potential
open Assignment.Discs

theorem nearby_real {P : ℝ → Prop} (hp : ∀ᵐ x : ℝ, P x) {x δ : ℝ}
    (hx : 0 < x) (hδ : 0 < δ) :
    ∃ y ∈ ball x δ, 0 < y ∧ P y := by
  obtain ⟨y,hy,hp⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos volume x (lt_min hx hδ)).ne' (ae_restrict_of_ae hp)
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (mem_ball.mp hy)
  rw [Real.dist_eq,abs_lt] at h1
  exact ⟨y,h2,by linarith,hp⟩

variable {p : ℝ} [Fact (0 < p)]

theorem two_angles {P : AddCircle p → Prop} (hp : ∀ᵐ θ ∂volume, P θ)
    (θ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : ℝ, 0 < y ∧ y < δ ∧ P (↑(θ+y)) ∧ P (↑(θ-y)) := by
  have h1 : ∀ᵐ u : AddCircle p ∂volume, P ((θ:AddCircle p)+u) :=
    (quasiMeasurePreserving_add_left volume (θ:AddCircle p)).ae hp
  have h2 : ∀ᵐ u : AddCircle p ∂volume, P ((θ:AddCircle p)-u) :=
    (quasiMeasurePreserving_sub_left volume (θ:AddCircle p)).ae hp
  have h3 := (Measure.ae_ne volume (0:AddCircle p)).and (h1.and h2)
  obtain ⟨u,hu,hne,h₁,h₂⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos volume (0:AddCircle p) hδ).ne' (ae_restrict_of_ae h3)
  have hm : |argument u| < δ := by rwa [argument_norm,←dist_zero_right]
  have hn : argument u ≠ 0 := abs_pos.mp (by rw [argument_norm];exact norm_pos_iff.mpr hne)
  rcases hn.lt_or_gt with h|h
  · refine ⟨-argument u,neg_pos.mpr h,by rwa [abs_of_neg h] at hm,?_⟩
    rw [←sub_eq_add_neg,sub_neg_eq_add,AddCircle.coe_sub,AddCircle.coe_add,argument_coe]
    exact ⟨h₂,h₁⟩
  refine ⟨argument u,h,by rwa [abs_of_pos h] at hm,?_⟩
  rw [AddCircle.coe_add,AddCircle.coe_sub,argument_coe]
  exact ⟨h₁,h₂⟩

theorem endpoint_neighborhood {Q : ℝ → ℤ → ℝ} (hq : ∀ k, Continuous (fun y => Q y k))
    {θ : ℝ} {i j : ℤ}
    (h : ∀ k, i < k → k < j → Q θ i < Q θ k ∧ Q θ j < Q θ k) :
    ∀ᶠ y in 𝓝 θ, ∀ k, i < k → k < j → Q y i < Q y k ∧ Q y j < Q y k := by
  have hp : ∀ᶠ y in 𝓝 θ, ∀ k ∈ Ioo i j, Q y i < Q y k ∧ Q y j < Q y k := by
    refine (finite_Ioo i j).eventually_all.mpr ?_
    intro k hk
    obtain ⟨h₁,h₂⟩ := h k hk.1 hk.2
    exact ((hq i).continuousAt.eventually_lt (hq k).continuousAt h₁).and
      ((hq j).continuousAt.eventually_lt (hq k).continuousAt h₂)
  exact hp.mono fun _ hy k hl hr => hy k ⟨hl,hr⟩

theorem secant_angles {P : AddCircle p → Prop} (hp : ∀ᵐ θ ∂volume, P θ)
    {θ δ : ℝ} (hδ : 0 < δ) {G : ℝ → Prop} (hg : ∀ᶠ y in 𝓝 θ, G y) :
    ∃ y : ℝ, 0 < y ∧ y < δ ∧ P (↑(θ+y)) ∧ G (θ+y) ∧ P (↑(θ-y)) ∧ G (θ-y) := by
  obtain ⟨R,hR,hb⟩ := Metric.mem_nhds_iff.mp hg
  obtain ⟨y,hy,hy',h1,h2⟩ := two_angles hp θ (lt_min hδ hR)
  obtain ⟨h3,h4⟩ := lt_min_iff.mp hy'
  refine ⟨y,hy,h3,h1,hb ?_,h2,hb ?_⟩
  · rwa [mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos hy]
  rw [mem_ball,Real.dist_eq,show θ-y-θ = -y by ring,abs_neg,abs_of_pos hy]
  exact h4

end XXZ.Step70.Angles.Potential
end
