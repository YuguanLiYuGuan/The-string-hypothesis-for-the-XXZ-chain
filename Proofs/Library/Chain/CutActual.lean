import AnnalsGibbs.BondOrder

/-! The two comparisons in `Gibbs.Bond.xxz_order` use the same bound
for the end terms and the removed bond. Continuity lets us fix that
bound before choosing the field, the lengths and the order of the blocks.
We use `Filter.Tendsto.eventually` from mathlib4 v4.36.0 (Apache-2.0). -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original
open Filter Gibbs Gibbs.Bond
open scoped Topology MatrixOrder ComplexOrder

theorem cut_bound_near (b z₀ Δ gL gR : ℝ) :
    ∃ B : ℝ, ∀ᶠ z : ℝ in 𝓝 z₀, bound b z Δ gL gR ≤ B := by
  let B := bound b z₀ Δ gL gR + 1
  have hc : Continuous (fun z : ℝ => bound b z Δ gL gR) := by
    unfold bound size
    fun_prop
  have hb : ∀ᶠ z : ℝ in 𝓝 z₀, bound b z Δ gL gR < B :=
    (hc.tendsto z₀).eventually (gt_mem_nhds (lt_add_one _))
  exact ⟨B,hb.mono fun _ hz => hz.le⟩

theorem cut_actual_both (b z₀ Δ gL gR φ : ℝ) (periodic : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℝ in 𝓝 z₀, ∀ (o : Bool) (n d : ℕ),
      let X := state (exponent b z Δ gL gR φ periodic (n+d))
      let Y := Product.join o (state (freeExponent b z Δ n)) (state (freeExponent b z Δ d))
      X ≤ (C:ℂ) • Y ∧ Y ≤ (C:ℂ) • X := by
  obtain ⟨B,hB⟩ := cut_bound_near b z₀ Δ gL gR
  refine ⟨(((Real.exp (uniformCost B / 2))^2)^2)^2, by positivity, ?_⟩
  exact hB.mono fun z hz o n d => xxz_order b z Δ gL gR φ periodic o n d hz

theorem cut_actual (b z₀ Δ gL gR φ : ℝ) (periodic : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℝ in 𝓝 z₀, ∀ (o : Bool) (n d : ℕ),
      state (exponent b z Δ gL gR φ periodic (n+d)) ≤
        (C:ℂ) • Product.join o (state (freeExponent b z Δ n)) (state (freeExponent b z Δ d)) := by
  obtain ⟨C,hC,h⟩ := cut_actual_both b z₀ Δ gL gR φ periodic
  exact ⟨C,hC,h.mono fun _ hz o n d => (hz o n d).1⟩

#print axioms cut_bound_near
#print axioms cut_actual_both
#print axioms cut_actual

end XXZ.AnnalsGibbs.Original
end
