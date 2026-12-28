import XXZ.PhaseFourSmoothCost

/-! Uniformity on a fixed window. The bound is independent of N,
the retained subcollection and the values of the unselected roots. -/
noncomputable section
open Filter Set Complex
open scoped Topology
namespace XXZ.Step70.Smooth
open Angles.Phase

open Finset Angles Angles.Assignment Angles.Potential Step65.Ray
variable {α a x : ℝ} {t : Contour.Extension α} {n i : ℕ} 
open Volume Volume.Window
variable {q b p f : ℕ} {w : Window n q b p f}
  {ι : Type} [DecidableEq ι] {d : ι → ℕ}
open Harmonic Angles.Contour
attribute [local instance] XXZ.Step70.Harmonic.period

variable {l M C : ℝ} {P : Polynomial ℂ} {A : w.Arrangement d}
  {V : ℂ} {m : ι} {r : Fin t.u → ℂ} {H B : ℂ}

def Uniform (t : Extension α) (a l M δ C : ℝ) : Prop :=
  ∀ x ∈ Icc l M, ∀ r H B, Close t a x r H B δ →
    Core t r a x H B ∧ ‖rem t r a x H B‖ ≤ C

theorem uniform_cost (hi : Irrational α) (hl : 0 < l) (M : ℝ) (t : Extension α)
    {β : ℕ → ℝ} (hb : Tendsto β atTop (𝓝 α))
    {δ : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0)) :
    ∃ C : ℝ, ∀ᶠ i in atTop, Uniform t (β i) l M (δ i) C := by
  by_contra! h
  have hm (k : ℕ) : ∃ i ≥ k, ¬ Uniform t (β i) l M (δ i) k :=
    frequently_atTop.mp (h k) k
  choose p hp hf using hm
  unfold Uniform at hf
  push Not at hf
  choose u hu r H B hc hr using hf
  obtain ⟨y,hy,φ,hφ,he⟩ := isCompact_Icc.tendsto_subseq hu
  have ht := hφ.tendsto_atTop
  have hg := (tendsto_atTop_mono hp tendsto_id).comp ht
  obtain ⟨ha,hb'⟩ := cost_seq (r:=r ∘ φ) (H:=H ∘ φ) (B:=B ∘ φ)
    hi (hl.trans_le hy.1) he (hb.comp hg) (hd.comp hg) (fun i => hc (φ i))
  let b : ℝ := ‖rem t (model t y) α y y y‖ + 1
  have hv := hb'.norm.eventually_lt_const (show ‖rem t (model t y) α y y y‖ < b by
    unfold b;linarith)
  obtain ⟨i,h₁,h₂,h₃⟩ := (ha.and (hv.and ((tendsto_natCast_atTop_atTop.comp ht).eventually
    (eventually_ge_atTop b)))).exists
  exact (hr (φ i) h₁).not_ge (h₂.le.trans h₃)

theorem good_full (h : full A m V x ≠ 0) :
    Good A m (x+V) := by
  unfold full at h
  rw [Pi.mul_apply] at h
  have h₁ := left_ne_zero_of_mul h
  have h₂ := right_ne_zero_of_mul h
  exact ⟨fun j => sub_ne_zero.mp
    (prod_ne_zero_iff.mp h₁ j (mem_univ _)),
    fun j hj => sub_ne_zero.mp (prod_ne_zero_iff.mp h₂ j hj)⟩

set_option maxHeartbeats 650000 in
theorem core_estimate {δ : ℝ} (hl : 0 < l) (h : Uniform t a l M δ C)
    (hx : x ∈ Icc l M) (hc : Close t a x r H B δ)
    (hp : Factors A m P r) (hd : DiscVertices t n P a x H B) :
    ‖logDeriv (fun z => (-1:ℂ)/smoothed t n P a H B z) x - ideal A m t a x‖ ≤ C := by
  obtain ⟨hu,hv⟩ := h x hx r H B hc
  have hm : (x:ℂ) ∈ Metric.closedBall (x:ℂ) (circleRadius n) :=
    Metric.mem_closedBall_self (by unfold circleRadius;positivity)
  obtain ⟨_,h₀,h₃⟩ := hd.exterior _ hm
  obtain ⟨h₂,h₁⟩ := hd.interior _ hm
  have hf₀ := hp.expr a 0
  have hf₁ := hp.drop hu.first
  have hf₃ := hp.expr a (t.u+1)
  rw [Nat.zero_add] at hf₀
  rw [Nat.add_comm 1] at hf₁
  rw [Nat.add_right_comm] at hf₃
  rw [hf₀,Pi.mul_apply] at h₀
  rw [hf₁,Pi.mul_apply] at h₁
  rw [hp.drop hu.last,Pi.mul_apply] at h₂
  rw [hf₃,Pi.mul_apply] at h₃
  rw [quotient_main (hl.trans_le hx.1) hu hp
    (good_full (right_ne_zero_of_mul h₀)) (good_full (right_ne_zero_of_mul h₁))
    (good_full (right_ne_zero_of_mul h₂)) (good_full (right_ne_zero_of_mul h₃)),
    add_sub_cancel_left]
  exact hv

end XXZ.Step70.Smooth
end
