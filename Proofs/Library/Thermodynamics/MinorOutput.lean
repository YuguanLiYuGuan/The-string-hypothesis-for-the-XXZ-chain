import XXZ.PhaseFourMinorWindow
import XXZ.PhaseFourDetGramRate

/-! Comparison (8) with its entire dependence on the discarded mass.
The right side is independent of the chosen finite window. -/
noncomputable section
open Matrix Real Set MeasureTheory Filter
open scoped Topology
namespace XXZ.Step70.Volume
open Angles
variable {n q b p a : ℕ → ℕ} {τ : ℕ → Measure ℝ} {x : ∀ i, Fin (q i) → ℝ}
  {l M α t β C : ℝ} {k : ℕ}


theorem Centers.determinant (hM : MultiplicationEstimate) (h : Centers α k l M τ n x)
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
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in atTop, |log ‖(J i).det‖ - (w i).mainTerm| / (n i:ℝ)^2 ≤
        (24*A+heightCost A+24*A*(8+20*C))*detOmega β + δ := by
  have hΩ : β ≤ detOmega β := by
    rcases hβ.1.eq_or_lt with h|h
    · rw [←h,detOmega_zero]
    exact le_mul_of_one_le_right h.le (le_add_of_nonneg_right (log_nonneg ((one_le_div h).mpr hβ.2)))
  have hsize (ε : ℝ) (he : 0 < ε) : ∀ᶠ i in atTop,
      ∀ D : Finset (Fin (2*q i)), D.card ≤ 2*b i →
        (∑ j ∈ D, both x e f i j)/n i ≤ 2*((8+20*C)*detOmega β) + ε := by
    filter_upwards [h.largest hα hC hρ hβ hb (half_pos he)] with i hi D hD
    simp only [both,Finset.sum_add_distrib,add_div]
    linarith only [hi D (e i) hD,hi D (f i) hD]
  have hpos : 0 ≤ heightCost A := by
    unfold heightCost
    have hu := log_nonneg (show (1:ℝ)≤2 by norm_num)
    have hv := log_nonneg (show (1:ℝ)≤10 by norm_num)
    linarith
  filter_upwards [determinant_rate hM hn w hA hB hc hg hb hsize hd] with i hi
  exact hi.trans (by linarith only [mul_le_mul_of_nonneg_left hΩ (show 0 ≤ 24*A+heightCost A by linarith)])

end XXZ.Step70.Volume
end
