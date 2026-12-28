import StringsIX.ThermoConclusion
import StringsIX.ThermoDecay
import StringsIX.ThermoTail
import StringsIX.ThermoMix

/-! Full XXZ ensemble, all real fields. Sector concentration is proved for
both boundary conditions. The final assembly applies to arbitrary sector
failure probabilities; it never replaces a sector by a grand canonical one. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Filter Product Real XXZ.StringsIX.SlopeIX XXZ.StringsIX.Ensemble
open scoped Topology
set_option maxHeartbeats 1100000
variable (b Δ z gL gR φ : ℝ) (periodic : Bool)

def thermalDensity (b Δ z : ℝ) : ℝ := deriv (pressure b Δ) z + 1/2

theorem thermal_interior : thermalDensity b Δ z ∈ Set.Ioo (0:ℝ) 1 := by
  have hh : deriv (pressure b Δ) z ∈ Set.Ioo (-(1/2)) (1/2) :=
    (physical_derivative b Δ).2 ▸ Set.mem_range_self z
  unfold thermalDensity
  constructor <;> linarith [hh.1,hh.2]

def thermalWeights (b Δ z gL gR φ : ℝ) (periodic : Bool) (L m : ℕ) :=
  mass m (exponent b z Δ gL gR φ periodic L)

theorem thermal_tail (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun L => outside (thermalWeights b Δ z gL gR φ periodic)
      (thermalDensity b Δ z) L ε) atTop (𝓝 0) := by
  let ν := thermalDensity b Δ z
  obtain ⟨h₀,h₁⟩ : 0 < ν ∧ ν < 1 := thermal_interior b Δ z
  obtain ⟨l,hl,hl'⟩ := exists_between (max_lt h₀ (show ν-ε < ν by linarith))
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min h₁ (show ν < ν+ε by linarith))
  obtain ⟨hl₀,hlε⟩ := max_lt_iff.mp hl
  obtain ⟨hr₁,hrε⟩ := lt_min_iff.mp hr'
  obtain ⟨_,h⟩ := compare_cosh b Δ
  obtain ⟨u,hu⟩ := minimizer_density (pressure_convex b Δ) (linear_bounds h).1
    ⟨hl₀,hl'.trans h₁⟩
  obtain ⟨v,hv⟩ := minimizer_density (pressure_convex b Δ) (linear_bounds h).1
    ⟨h₀.trans hr,hr₁⟩
  have hz : IsSubgradient (pressure b Δ) z (ν-1/2) := by
    simp only [ν,thermalDensity,add_sub_cancel_right]
    exact subgradient_of_hasDerivAt (pressure_convex b Δ) ((pressure_diff b Δ) z).hasDerivAt
  have hzu := field_lt (pressure_unique b Δ) (pressure_strict b Δ) hu hz (by linarith)
  have hzv := field_lt (pressure_unique b Δ) (pressure_strict b Δ) hz hv (by linarith)
  obtain ⟨A,c,ha,hc,hA⟩ := physical_mass gL gR φ periodic hu (sub_pos.mpr hlε) hzu.ne'
  obtain ⟨B,d,hb,hd,hB⟩ := physical_mass gL gR φ periodic hv (sub_pos.mpr hrε) hzv.ne
  apply sum_tail (fun n => mass_nonneg (exponent_self b z Δ gL gR φ periodic n)) hc hd ha hb
  · intro n m hn hm
    change (m:ℝ)/n ≤ ν-ε at hm
    exact hA n m hn (fun _ => by linarith) (fun h' => (hzu.asymm h').elim)
  · intro n m hn hm
    change ν+ε ≤ (m:ℝ)/n at hm
    exact hB n m hn (fun h' => (hzv.asymm h').elim) (fun _ => by linarith)

theorem thermal_mixture (f : ℕ → ℕ → ℕ → ℝ)
    (hf : ∀ k L m, f k L m ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ m : ℕ → ℕ, (∀ L, m L ≤ L) →
        Tendsto (fun L => (m L:ℝ)/L) atTop (𝓝 (thermalDensity b Δ z)) →
        ∃ k, Tendsto (fun L => f k L (m L)) atTop (𝓝 0)) :
    ∃ k, Tendsto (fun L => ∑ m ∈ Finset.range (L+1),
      thermalWeights b Δ z gL gR φ periodic L m * f k L m) atTop (𝓝 0) :=
  from_sectors (fun n => mass_nonneg (exponent_self _ _ _ _ _ _ _ n))
    (fun n => mass_total (exponent_self _ _ _ _ _ _ _ n))
    (thermal_tail b Δ z gL gR φ periodic) f hf h

#print axioms thermal_interior
#print axioms thermal_tail
#print axioms thermal_mixture
end XXZ.AnnalsGibbs.Gibbs.Bond
end
