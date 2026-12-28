import XXZ.PhaseFourFluxInv
import XXZ.PhaseFourGAngleWeakRegular

/-! A uniform price for the inverse of each Lagrange denominator,
independent of the size of the fixed window. -/
noncomputable section
open Finset Real
namespace XXZ.Step70.Volume
open Step68.Shift Angles
variable {n q b p a : ℕ} {w : Window n q b p a}

open Filter
open scoped Topology

namespace Slice
open Set MeasureTheory
variable {l M C d α : ℝ} {k : ℕ} {τ : ℕ → Measure ℝ}
  {N Q : ℕ → ℕ} {X : ∀ i, Fin (Q i) → ℝ}


theorem denom_of_centers (h : Centers α k l M τ N X)
    (hα : α ∈ Ioo (0:ℝ) 1) (hC : 0 ≤ C) (hρ : ∀ j, (ordinaryRow α j).Bounded C)
    (κ : Type*) [Fintype κ] (hd : 0 < d) (hn : Tendsto N atTop atTop) :
    ∀ᶠ i in atTop, ∀ (r : Fin (Q i) → ℂ) (label : Fin (Q i) → κ)
      (θ : Fin (Q i) → ℝ), Q i ≤ N i → Spaced Finset.univ label (X i) (2*N i/d) →
      (∀ j k, j ≠ k → ((N i:ℝ)^6)⁻¹ ≤ ‖r j - r k‖) →
      (∀ j, ‖r j - detX (X i j) (θ j)‖ ≤ (1/(N i:ℝ)^6)/2) →
      ∀ j, ‖(denominator r j)⁻¹‖ ≤ exp ((omittedBound C+1)*N i) := by
  filter_upwards [h.normalized_bound hα hC hρ κ hd 7 hn,
    hn.eventually (eventually_ge_atTop 2)] with i hi hm r label θ hq hs hr he j
  have h₂ : 2 ≤ (N i:ℝ) := by exact_mod_cast hm
  have hp : 0 < (N i:ℝ) := lt_of_lt_of_le (by norm_num) h₂
  have hu : 1 ≤ (N i:ℝ)^6 := one_le_pow₀ (by linarith)
  refine inverse_bound j (by positivity : 0 < 1/(N i:ℝ)^6)
    ((div_le_one (by positivity)).mpr hu) hq
    (fun k hk => by simpa only [one_div] using hr k j hk) he ?_
  intro ψ hψ
  obtain ⟨x,φ,hx,hφ⟩ := Angles.Potential.omitted_coordinate (r j)
  rw [←hφ] at hψ ⊢
  refine hi label ψ x φ (by simpa) hs hx ?_
  intro u hu
  refine le_trans ?_ (hψ u hu)
  field_simp
  <;> linarith

end Slice
end XXZ.Step70.Volume
end

