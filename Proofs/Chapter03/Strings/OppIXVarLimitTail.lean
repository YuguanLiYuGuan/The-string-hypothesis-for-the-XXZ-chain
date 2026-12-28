import StringsIX.OppIXVarLimit
import StringsIX.OppIXConserve
import StringsIX.OppIncrBounds

/-! The bulk mean of the finite insertion in eq:local is exactly a
partial sum of the means of its increments. Exponential control of
the increments gives one error bound for a whole field neighbourhood.
The last two results use the actual opposite-shift response. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open Filter hiding join
open Centered Centered.Cluster Opp
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 500000
variable {b w z Δ B C γ δ : ℝ} {H : Product.State} {n k : ℕ}
  {F Y : (k : ℕ) → Physical (k+1)}
open Product.ScalarQuotient Step61.Site.Fusion Step61.Site.Fusion.Spin.MetricForm.Line

theorem preserves_of_diffF (h : ∀ k, Preserves (diffF F k)) (k : ℕ) :
    Preserves (F k) := by
  induction k with
  | zero => exact h 0
  | succ k ih =>
    intro x y hxy
    by_cases hd : diffF F (k+1) x y = 0
    · exact join_one_preserves ih 1 x y (fun hz => hxy (by
        rw [diffF_succ,Matrix.sub_apply,hz,sub_zero] at hd
        exact hd))
    exact h _ x y hd

theorem blockMean_diffF_error (hu : uniformBulk b z Δ)
    (hX : ∀ k, Preserves (diffF F k)) (hb : ∀ k, ‖diffF F k‖ ≤ B) (hd : 0 < δ)
    (he : ∀ᶠ w in 𝓝 z, ∀ k, freeNorm (rootAt b w Δ) (diffF F k) +
      freeNorm (rootAt b w Δ) (diffF F k)ᴴ ≤ B * Real.exp (-δ*k)) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ w in 𝓝 z, ∀ k : ℕ,
      ‖bulkMean (freeExponent b w Δ) (translates false F) k -
        blockMean (diffF F) b w Δ‖ ≤ D * Real.exp (-δ*(k+1:ℕ)) := by
  have hB := (norm_nonneg _).trans (hb 0)
  obtain ⟨J,hJ⟩ := field_bound b z Δ
  obtain ⟨C,γ,hC,hg,hw⟩ := hu
  let A := (1+cutConstant J)*B
  have hA : 0 ≤ A := by have hp := cutConstant_pos J; unfold A; positivity
  have hp := hA.trans (seriesCost_ge hA hd)
  refine ⟨seriesCost A δ + 1,by positivity,?_⟩
  filter_upwards [hw,he,hJ] with w ha he' hj k
  have hr := (block_local_returns hX hb he').xxz hB hj (translates_inserted false (diffF F))
  have hz := hr.bulk (free_self b w Δ) (zero_le_one.trans hC) hg (ha.1 (diffF F) hX)
  have hf := ha.1 F (preserves_of_diffF hX)
  rw [← bulkMean_sum_diffF hg hf k]
  exact (series_tail hd hz (k+1)).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le)

theorem bulkMean_tendsto_of_error {D : ℝ} {a : ℕ → ℂ} {x : ℂ} (hd : 0 < δ)
    (he : ∀ k : ℕ, ‖a k - x‖ ≤ D * Real.exp (-δ*(k+1:ℕ))) :
    Tendsto a atTop (𝓝 x) := by
  have ht := (exp_decay D hd).comp (tendsto_add_atTop_nat 1)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with k hk
  rw [dist_eq_norm]
  exact (he k).trans_lt hk

theorem blockMean_diffF_tendsto (hu : uniformBulk b z Δ)
    (hX : ∀ k, Preserves (diffF F k)) (hb : ∀ k, ‖diffF F k‖ ≤ B) (hd : 0 < δ)
    (he : ∀ᶠ w in 𝓝 z, ∀ k, freeNorm (rootAt b w Δ) (diffF F k) +
      freeNorm (rootAt b w Δ) (diffF F k)ᴴ ≤ B * Real.exp (-δ*k)) :
    Tendsto (bulkMean (freeExponent b z Δ) (translates false F)) atTop
      (𝓝 (blockMean (diffF F) b z Δ)) := by
  obtain ⟨D,_,h⟩ := blockMean_diffF_error hu hX hb hd he
  exact bulkMean_tendsto_of_error hd h.self_of_nhds

variable {c : Model}

theorem response_scale_ne (c : Model) :
    Spin.scalar (c.s-1) (anisotropy c.t) (c.w/2) ≠ 0 := by
  have hi : (anisotropy c.t).re = 0 := by simp [anisotropy]
  have hw : (c.w/2).re ≠ 0 := by simp [c.hw]
  exact mul_ne_zero (sinh_off (by simp [hi,c.hw])) (sinh_off hw)

theorem strip.response_bulk_error (h : c.strip) (hp : Interior (c.s-1) (anisotropy c.t))
    (hu : uniformBulk b z Δ) :
    ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧ ∀ᶠ w in 𝓝 z, ∀ k : ℕ,
      ‖bulkMean (freeExponent b w Δ) (translates false (response hp (c.w/2))) k -
        blockMean (diffF (response hp (c.w/2))) b w Δ‖ ≤ D * Real.exp (-δ*(k+1:ℕ)) := by
  obtain ⟨B,K,δ,hc⟩ := caps_exists c h hp b z Δ
  have hz := hc.self_of_nhds
  have hg := response_scale_ne c
  obtain ⟨D,hD,he⟩ := blockMean_diffF_error hu (response_diffF_preserves hp (c.w/2))
    (fun k => (hz.increment hg k).1) hz.dg
    (hc.mono fun _ ha k => (ha.increment hg k).2)
  exact ⟨D,δ,hD,hz.dg,he⟩

theorem strip.response_bulk_limit (h : c.strip) (hp : Interior (c.s-1) (anisotropy c.t))
    (hu : uniformBulk b z Δ) :
    Tendsto (bulkMean (freeExponent b z Δ) (translates false (response hp (c.w/2))))
      atTop (𝓝 (blockMean (diffF (response hp (c.w/2))) b z Δ)) := by
  obtain ⟨D,δ,_,hd,he⟩ := h.response_bulk_error hp hu
  exact bulkMean_tendsto_of_error hd he.self_of_nhds

#print axioms XXZ.StringsIX.Resonance.Model.preserves_of_diffF
#print axioms XXZ.StringsIX.Resonance.Model.blockMean_diffF_error
#print axioms XXZ.StringsIX.Resonance.Model.bulkMean_tendsto_of_error
#print axioms XXZ.StringsIX.Resonance.Model.blockMean_diffF_tendsto
#print axioms XXZ.StringsIX.Resonance.Model.response_scale_ne
#print axioms XXZ.StringsIX.Resonance.Model.strip.response_bulk_error
#print axioms XXZ.StringsIX.Resonance.Model.strip.response_bulk_limit
end XXZ.StringsIX.Resonance.Model
end
