import StringsIX.ThermoMass

/-! For the two-sided bound in the local limit theorem we use both
directions of the normalized state comparison in S8. The field tends to z,
so one constant in boundary_local works for every sufficiently long chain. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original
open Filter Gibbs Gibbs.Bond
open scoped Topology

/-- Both boundary conditions are compared to the free chain at the same
field and in the same sector. The comparison factor is independent of L. -/
theorem boundary_mass_comparison {b Δ z B : ℝ} (gL gR φ : ℝ) (periodic : Bool)
    (L m : ℕ) (hB : bound b z Δ gL gR ≤ B) :
    mass m (freeExponent b z Δ L) ≤ cutPrice B * mass m (exponent b z Δ gL gR φ periodic L) ∧
    mass m (exponent b z Δ gL gR φ periodic L) ≤ cutPrice B * mass m (freeExponent b z Δ L) := by
  have he := exponent_self b z Δ gL gR φ periodic L
  have hf := free_self b z Δ L
  have h := relative_bound (half_sq he) (half_sq hf) (partition_pos he) (partition_pos hf)
    (relative_single (boundary_local b z Δ gL gR φ periodic L hB))
  exact ⟨compare_mass m h.2, compare_mass m h.1⟩

theorem boundary_local_clt {b Δ z a : ℝ} {Z : ℕ → ℝ} {M : ℕ → ℕ}
    (gL gR φ : ℝ) (periodic : Bool)
    (h : Tendsto (fun L : ℕ => Real.sqrt (L : ℝ) * mass (M L) (freeExponent b (Z L) Δ L))
      atTop (𝓝 a)) (ha : 0 < a) (hZ : Tendsto Z atTop (𝓝 z)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ L : ℕ in atTop,
      c / Real.sqrt (L : ℝ) ≤ mass (M L) (exponent b (Z L) Δ gL gR φ periodic L) ∧
      mass (M L) (exponent b (Z L) Δ gL gR φ periodic L) ≤ C / Real.sqrt (L : ℝ) := by
  let B := bound b z Δ gL gR + 1
  let p := cutPrice B
  have hp : 0 < p := by unfold p cutPrice; positivity
  have hc : Continuous (fun x : ℝ => bound b x Δ gL gR) := by
    unfold bound size
    fun_prop
  have hb : ∀ᶠ L : ℕ in atTop, bound b (Z L) Δ gL gR < B :=
    ((hc.tendsto z).comp hZ).eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨(a/2) / p,p * (a+1),by positivity,by positivity,?_⟩
  filter_upwards [hb,h.eventually (lt_mem_nhds (half_lt_self ha)),
    h.eventually (gt_mem_nhds (lt_add_one _)),eventually_gt_atTop (0:ℕ)] with L hB hlo hhi hL
  obtain ⟨h₁,h₂⟩ := boundary_mass_comparison gL gR φ periodic L (M L) hB.le
  have hs : 0 < Real.sqrt (L : ℝ) := by positivity
  constructor
  · rw [div_le_iff₀ hs,div_le_iff₀ hp]
    refine (hlo.le.trans (mul_le_mul_of_nonneg_left h₁ hs.le)).trans_eq ?_
    unfold p
    ring
  · rw [le_div_iff₀ hs]
    refine (mul_le_mul_of_nonneg_right h₂ hs.le).trans ?_
    rw [mul_assoc, mul_comm _ (Real.sqrt (L:ℝ))]
    exact mul_le_mul_of_nonneg_left hhi.le hp.le

end XXZ.AnnalsGibbs.Original
