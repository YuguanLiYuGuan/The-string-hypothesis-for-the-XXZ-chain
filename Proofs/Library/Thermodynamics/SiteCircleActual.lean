import XXZ.PhaseFourSiteCircleRadius
import XXZ.PhaseFourSiteFusionZhou

/-! Uniform ordered-site estimates on the same formula P.
The matrix symmetries and the choice of P are unconditional.
The entry bound additionally uses the tensor fusion relation. -/
noncomputable section
open Complex
namespace XXZ.Step61.Site.Station
open Step33 Step37 Step37.FcWronskian

theorem actual : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ n : ℕ, ∃ P : Formula n, UnscaledRead P ∧
    ∀ η : ℂ, Step65.Det.Pivots n η → η.re=0 →
      (∀ θ, Eligible P η θ) ∧ Curves P η (c*‖sinh η‖) := by
  obtain ⟨c,hc,hc1,h⟩ := curves
  refine ⟨c,hc,hc1,?_⟩
  intro n
  obtain ⟨P,hP,he⟩ := regular_read n
  refine ⟨P,hP,?_⟩
  intro η hp hi
  have hv := he η hp.sinh_ne (pivot_all hp)
  exact ⟨hv,h hP hv hp hi⟩

theorem measured {n : ℕ} {η : ℂ} {δ : ℝ} {P : Formula n}
    (hP : UnscaledRead P) (he : ∀ θ, Eligible P η θ) (hi : η.re = 0)
    (hd : 0 < δ) (hl : δ ≤ 1) (hp : ∀ j : ℕ, 1 ≤ j → j ≤ n → δ ≤ ‖sinh (j*η)‖)
    (hr : ∀ θ : FcSite n, (∀ i, ‖θ i‖ ≤ 1/8) → Fusion.Zhou.Recurrence η θ) :
    ∃ K : ℝ, 0 < K ∧ K ≤ Real.exp (200*n)/δ ∧
      ∀ θ : FcSite n, (∀ i, ‖θ i‖ ≤ 1/8) → ∀ j : Index n, ∀ s t : Word n,
        ‖recovered P (η,θ) j s t‖ ≤ K := by
  refine ⟨_,div_pos (Real.exp_pos _) hd,le_rfl,?_⟩
  intro θ hθ j s t
  have hn : 0 < n := by rcases j with j|j <;> exact Nat.zero_lt_of_lt j.isLt
  exact Fusion.coefficient_bound hn hP (he θ) hi hd hl hp hθ
    ((hr θ hθ).hierarchy hi (he θ).1 hθ) j s t

end XXZ.Step61.Site.Station

end
