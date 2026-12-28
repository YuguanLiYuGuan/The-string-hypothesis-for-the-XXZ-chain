import XXZ.PhaseFourMinorScaled

/-! Transfer a bound on sublists of endpoint weights to the volume
comparison. Neither the coefficient B nor the rank enters the limit. -/
noncomputable section
open Matrix Real Filter
open scoped Topology
namespace XXZ.Step70.Volume

theorem rate {m N : ℕ → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)]
    {n b : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {C B : ℝ} (hC : 2 ≤ C) (hB : C ≤ B)
    {w : ∀ i, m i → ℝ}
    {J : ∀ i, Matrix (N i) (N i) ℂ}
    {U : ∀ i, Matrix (N i) (m i) ℂ}
    {V : ∀ i, Matrix (m i) (N i) ℂ}
    (hc : ∀ᶠ i in atTop, Conditions (n i) (b i) C B (w i) (J i) (U i) (V i))
    {β A : ℝ} (hb : Tendsto (fun i => (b i:ℝ) / n i) atTop (𝓝 β))
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ D : Finset (m i), D.card ≤ 2*b i →
      (∑ j ∈ D, w i j)/n i ≤ A + ε)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in atTop, |log ‖(J i).det‖ + log (columns (U i)) + log (rows (V i))|/(n i:ℝ)^2 ≤
      24*C*β + 12*C*A + δ := by
  have hp : 0 < C := by linarith
  have hr : Tendsto (fun i => (n i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have ht : Tendsto (fun i => small B (n i) + 24*C*((b i:ℝ)/n i)) atTop (𝓝 (24*C*β)) :=
    by simpa only [Function.comp_def, zero_add] using ((small_zero B).comp hn).add (hb.const_mul (24*C))
  filter_upwards [hc,ha (δ/(24*C)) (by positivity),hr.eventually (eventually_ge_atTop 2),
    (tendsto_log_atTop.comp hr).eventually (eventually_ge_atTop 1),
    ht.eventually (gt_mem_nhds (show 24*C*β < 24*C*β + δ/2 by linarith))]
    with i hi he h₂ hl hg
  obtain ⟨D,hD,h⟩ := hi.error hC hB h₂ hl
  apply h.trans
  have h₀ := mul_le_mul_of_nonneg_left (he D hD) (show 0 ≤ 12*C by positivity)
  have h₁ : 12*C*(δ/(24*C))=δ/2 := by field_simp;ring
  linarith only [h₀,h₁,hg]

end XXZ.Step70.Volume
end

