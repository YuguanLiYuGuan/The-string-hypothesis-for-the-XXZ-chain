import StringsIX.BoundaryEigen
import StringsIX.XiGibbs

/-! Removal of the factor p_s on the high-probability filter. The
averaged bound may be obtained directly or by interpolation at resonance. -/
noncomputable section
namespace XXZ.StringsIX.Prob
open Filter AnnalsGibbs.Inversion
open scoped Topology Classical
variable {ι : ℕ → Type} [∀ L, Fintype (ι L)] (w : Weights ι)

theorem of_first_moment (f : Sigma ι → ℂ)
    (h : Tendsto (fun L => ∑ i, w.p L i * ‖f ⟨L,i⟩‖) atTop (𝓝 0)) :
    Tendsto f (large w) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  rw [eventually_iff]
  have H := h.div_const ε
  rw [zero_div] at H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (pos w _)
  intro L
  rw [le_div_iff₀ he,fail,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  simp only [Set.mem_ofPred_eq,dist_zero_right]
  split
  · exact (zero_mul _).le.trans (mul_nonneg (w.pos _ _) (norm_nonneg _))
  · exact mul_le_mul_of_nonneg_left (le_of_not_gt (by assumption)) (w.pos _ _)

theorem one_of_control {U : Set ℂ} {v : ℂ} (hv : v ∈ U)
    {F : ∀ L, ι L → ℂ → ℂ} {γ : ℝ} (h : Control w.p F U γ)
    {p : Sigma ι → ℂ} (hp : ∀ᶠ x in large w, F x.1 x.2 v = p x - 1) :
    Tendsto p (large w) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hd := (Real.tendsto_exp_atBot.comp
    ((tendsto_natCast_atTop_atTop.comp (length w) : Tendsto (fun x : Sigma ι => (x.1:ℝ)) _ _).const_mul_atTop_of_neg
      (show - (γ/2) < 0 by linarith [h.1])))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
  · exact Eventually.of_forall fun _ => norm_nonneg _
  filter_upwards [compact w F _ (h.2.2 {v} (Set.singleton_subset_iff.mpr hv) isCompact_singleton),hp]
    with x hx hx'
  rw [← hx']
  exact hx v (Set.mem_singleton _)

theorem Qprime {U : Set ℂ} {v : ℂ} (hv : v ∈ U)
    {F : ∀ L, ι L → ℂ → ℂ} {γ : ℝ} (h : Control w.p F U γ)
    {p b : Sigma ι → ℂ} (hp : ∀ᶠ x in large w, F x.1 x.2 v = p x - 1)
    {c P : ℂ} (hc : c ≠ 0) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (heval : ∀ᶠ L in atTop, ∑ i, w.p L i * ‖c*(p ⟨L,i⟩*b ⟨L,i⟩ - P)‖ ≤ e L) :
    Tendsto b (large w) (𝓝 P) := by
  apply Boundary.normalized hc (one_of_control w hv h hp)
  apply of_first_moment
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun L => Finset.sum_nonneg
      fun i _ => mul_nonneg (w.pos _ _) (norm_nonneg _)) heval

#print axioms of_first_moment
#print axioms one_of_control
#print axioms Qprime
end XXZ.StringsIX.Prob
end
