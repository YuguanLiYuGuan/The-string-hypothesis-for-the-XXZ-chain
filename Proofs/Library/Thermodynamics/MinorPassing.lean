import XXZ.PhaseFourMinorMeasure

/-! Combining (12), (16), and the finite string comparison. -/
noncomputable section
open Matrix Real Set MeasureTheory Filter
open scoped Topology
namespace XXZ.Step70.Volume
open Angles
variable {n q b p a : ℕ → ℕ} {τ : ℕ → Measure ℝ} {x : ∀ i, Fin (q i) → ℝ}
  {l M α t β C : ℝ} {k : ℕ}


theorem Centers.window (h : Centers α k l M τ n x)
    (hα : α ∈ Ioo (0:ℝ) 1) (hC : 0 ≤ C) (hρ : ∀ j, (ordinaryRow α j).Bounded C)
    (hβ : β ∈ Icc (0:ℝ) 1)
    (hb : Tendsto (fun i => (b i:ℝ)/n i) atTop (𝓝 β))
    (hn : Tendsto n atTop atTop)
    {A B : ℝ} (hA : 2 ≤ A) (hB : A ≤ B)
    (e f : ∀ i, Fin (2*q i) ≃ Fin (q i) × Bool)
    (w : ∀ i, Window (n i) (q i) (b i) (p i) (a i))
    (J : ∀ i, Matrix (Fin (n i + n i)) (Fin (n i + n i)) ℂ)
    (hc : ∀ᶠ i in atTop, Conditions (n i) (b i) A B (both x e f i)
      (J i) (w i).sourceMatrix (w i).targetMatrix)
    (hg : ∀ᶠ i in atTop, (w i).Geometry A B)
    (hp : ∀ᶠ i in atTop, ∀ j, (w i).γ j ≠ 0)
    {C₁ : ℝ} (h₁ : 0 ≤ C₁)
    (ht : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        ∃ c : (w i).Chain, c.Priced B C₁ β ((n i:ℝ)*ε) (windowIntegral α (ordinaryRow α) τ))
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in atTop, |log ‖(J i).det‖ / (n i:ℝ)^2 - windowIntegral α (ordinaryRow α) τ| ≤
        (24*A+heightCost A+24*A*(8+20*C)+C₁)*detOmega β + δ := by
  have hΩ : β ≤ detOmega β := by
    rcases hβ.1.eq_or_lt with h|h
    · rw [←h,detOmega_zero]
    exact le_mul_of_one_le_right h.le (le_add_of_nonneg_right (log_nonneg ((one_le_div h).mpr hβ.2)))
  have hB₀ : 0 ≤ B := by linarith
  have ht₀ : 0 < B+2 := by linarith
  let ε := (δ/2)/(B+2)
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : (B+2)*ε = δ/2 := mul_div_cancel₀ _ ht₀.ne'
  filter_upwards [h.determinant multiplication_estimate hα hC hρ hβ hb hn hA hB
    e f w J hc hg (half_pos hd),ht ε hε,hg,hp,hn.eventually (eventually_gt_atTop 0)]
    with i hD hW hG hP hi
  have hpos : 0 < (n i:ℝ) := by exact_mod_cast hi
  obtain ⟨c,hc⟩ := hW
  have hx := Window.Chain.price hG hB₀ hP hpos (mul_nonneg hpos.le hε.le) hc
  rw [mul_div_cancel_left₀ _ hpos.ne',hε'] at hx
  refine (abs_sub_le _ ((w i).mainTerm/(n i:ℝ)^2) _).trans ?_
  rw [←sub_div,abs_div,abs_of_pos (by positivity : 0 < (n i:ℝ)^2)]
  linarith only [hD,hx,mul_le_mul_of_nonneg_left hΩ h₁]

end XXZ.Step70.Volume
end
