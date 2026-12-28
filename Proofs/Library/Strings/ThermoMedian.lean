import StringsIX.ThermoMin
import StringsIX.ThermoConclusion

/-! The compact median tilt yields both a polynomially likely sector
and a field converging to the unique thermodynamic field. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Filter XXZ.StringsIX.SlopeIX XXZ.StringsIX.Thermo
open scoped Topology
variable {m : ℕ → ℕ} {b Δ ν z Z δ : ℝ}
set_option maxHeartbeats 1450000

theorem field_limit (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
    (s : ℕ → Set.Icc (-Z) Z) (hd : 0 < δ)
    (hh : ∀ᶠ n in atTop, δ ≤ mass (m n) (freeExponent b (s n).val Δ n)*((n:ℝ)+1)) :
    Tendsto (fun n => (s n).val) atTop (𝓝 z) := by
  obtain ⟨C,hc⟩ := compact_size (continuous_const (y:=b))
    (show Continuous (fun x : Set.Icc (-Z) Z => x.val) from continuous_subtype_val)
    (continuous_const (y:=Δ))
  have hs := subgradient_of_hasDerivAt (pressure_convex b Δ) hz
  obtain ⟨u,hu,hm⟩ := fixed_exists b Δ hν hν' ht
  have he := minimizer_unique (pressure_strict b Δ) hs hm
  subst u
  have lim := (hu.add (((ht.sub_const ν).abs).const_mul Z)).sub (log_vanish δ (uniformCost C))
  simp only [sub_self,abs_zero,mul_zero,sub_zero,add_zero] at lim
  apply approximate_tilt (pressure_convex b Δ) (pressure_strict b Δ) hs
    isCompact_Icc (fun n => (s n).property) lim
  filter_upwards [hh,eventually_gt_atTop 0] with n hn h₀
  rw [sector_shift] at hn
  have hh' := lower (μ:=ν) hd (by positivity) hn
    ((pressure_rate b Δ (s n).val (hc (s n))).2 n h₀)
    (abs_le.mpr (s n).property) le_rfl
  simp only [fixedLog]
  linarith only [hh']

theorem median_at_density (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b Δ) (ν-1/2) z) :
    ∃ (Z : ℝ) (s : ℕ → Set.Icc (-Z) Z) (δ : ℝ), 0 < δ ∧
      Tendsto (fun n => (s n).val) atTop (𝓝 z) ∧
      ∀ᶠ n in atTop, δ ≤ mass (m n) (freeExponent b (s n).val Δ n)*((n:ℝ)+1) := by
  obtain ⟨Z,_,s,δ,hd,h⟩ := bounded_field b Δ (interior_of_limit hν hν' ht)
  exact ⟨Z,s,δ,hd,field_limit hν hν' ht hz s hd h,h⟩

#print axioms field_limit
#print axioms median_at_density
end XXZ.AnnalsGibbs.Gibbs.Bond
end
