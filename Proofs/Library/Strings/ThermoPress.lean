import StringsIX.ThermoRate
import StringsIX.ThermoCut

/-! Existence and uniform O(1) error for the actual unconditioned pressure,
by combining the two-sided operator comparison with Fekete's lemma. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Filter Product
open scoped Topology
variable {C : ℝ} (b Δ z : ℝ)
set_option maxHeartbeats 1200000

def pressure (b Δ z : ℝ) := limUnder atTop (fun L : ℕ => freeLog b z Δ L / L)

theorem pressure_rate (hC : 16*size b z Δ ≤ C) :
    Tendsto (fun L : ℕ => freeLog b z Δ L / L) atTop (𝓝 (pressure b Δ z)) ∧
    ∀ L : ℕ, 0 < L → |freeLog b z Δ L - pressure b Δ z * L| ≤ uniformCost C := by
  obtain ⟨p,hp,hp'⟩ := StringsIX.Thermo.split_rate (freeLog_cut b z Δ hC)
  rw [pressure,hp.limUnder_eq]
  exact ⟨hp,hp'⟩

theorem free_pressure :
    Tendsto (fun L : ℕ => freeLog b z Δ L / L) atTop (𝓝 (pressure b Δ z)) :=
  (pressure_rate b Δ z le_rfl).1

theorem bounded_correction {f g : ℕ → ℝ} {p : ℝ}
    (ht : Tendsto (fun L : ℕ => f L / L) atTop (𝓝 p))
    (he : ∀ᶠ L in atTop, |g L - f L| ≤ C) :
    Tendsto (fun L : ℕ => g L / L) atTop (𝓝 p) := by
  have hz : Tendsto (fun L : ℕ => C / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl := ht.sub hz
  have hu := ht.add hz
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [he] with L hL
    simp only [Pi.sub_apply,← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hL).1]) (by positivity)
  · filter_upwards [he] with L hL
    simp only [Pi.add_apply,← add_div]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hL).2]) (by positivity)

theorem pressure_xxz (gL gR φ : ℝ) (periodic : Bool) :
    Tendsto (fun L : ℕ => Real.log (partition (exponent b z Δ gL gR φ periodic L)) / L)
      atTop (𝓝 (pressure b Δ z)) := by
  refine bounded_correction (C:=uniformCost (bound b z Δ gL gR)) (free_pressure b Δ z)
    (.of_forall fun L => ?_)
  exact split_logs (exponent_self _ _ _ _ _ _ _ _) (free_self _ _ _ _)
    (boundary_local b z Δ gL gR φ periodic L le_rfl)

#print axioms pressure_rate
#print axioms free_pressure
#print axioms pressure_xxz
end XXZ.AnnalsGibbs.Gibbs.Bond
end
