import StringsIX.ThermoField
import StringsIX.ThermoSqueeze

/-! The median tilt used in the proof of the inversion estimates yields
the canonical pressure without choosing a field by a finite-size derivative,
without a CLT and even without assuming differentiability of the pressure. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Filter Product
open scoped Topology
set_option maxHeartbeats 1300000
variable (b Δ : ℝ) {m : ℕ → ℕ} {ν Z z : ℝ}

def fixedLog (b Δ : ℝ) (m : ℕ → ℕ) (L : ℕ) :=
  Real.log (sectorZ (m L) (freeExponent b 0 Δ L)) / L

theorem fixed_upper (z : ℝ)
    (hp : ∀ᶠ L in atTop, 0 < sectorZ (m L) (freeExponent b 0 Δ L)) :
    ∀ᶠ L in atTop, fixedLog b Δ m L ≤
      freeLog b z Δ L / L - z*((m L:ℝ)/L-1/2) := by
  filter_upwards [hp,eventually_gt_atTop 0] with L hL h
  have hu := mass_upper (m L) (free_self b z Δ L)
  rw [sector_shift] at hu
  exact StringsIX.Thermo.upper hL (by positivity) hu

theorem fixed_positive (hm : Interior m) :
    ∀ᶠ L in atTop, 0 < sectorZ (m L) (freeExponent b 0 Δ L) := by
  obtain ⟨Z,_,s,δ,hd,h⟩ := bounded_field b Δ hm
  filter_upwards [h,eventually_gt_atTop 0] with L hL h₀
  rw [sector_shift] at hL
  exact StringsIX.Thermo.mass_pos hd (by positivity) hL

theorem fixed_exists (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun L => (m L:ℝ)/L) atTop (𝓝 ν)) :
    ∃ z : ℝ, Tendsto (fixedLog b Δ m) atTop (𝓝 (pressure b Δ z - z*(ν-1/2))) ∧
      ∀ u : ℝ, pressure b Δ z - z*(ν-1/2) ≤ pressure b Δ u - u*(ν-1/2) := by
  have hi := interior_of_limit hν hν' ht
  have hp := fixed_positive b Δ hi
  obtain ⟨A,ha,s,δ,hd,h⟩ := bounded_field b Δ hi
  obtain ⟨z,_,hz⟩ := local_minimum b Δ ha (ν-1/2)
  obtain ⟨C,hc⟩ := compact_size (continuous_const (y:=b))
    (show Continuous (fun x : Set.Icc (-A) A => x.val) from continuous_subtype_val)
    (continuous_const (y:=Δ))
  have lim (u : ℝ) := (free_pressure b Δ u).sub ((ht.sub_const (1/2)).const_mul u)
  let q := pressure b Δ z-z*(ν-1/2)
  have hl := ((tendsto_const_nhds (x:=q)).sub (((ht.sub_const ν).abs).const_mul A)).add
    (StringsIX.Thermo.log_vanish δ (uniformCost C))
  simp only [sub_self,abs_zero,mul_zero,sub_zero,add_zero] at hl
  have he : Tendsto (fixedLog b Δ m) atTop (𝓝 q) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl (lim z) ?_ (fixed_upper b Δ z hp)
    filter_upwards [h,eventually_gt_atTop 0] with L hL h₀
    rw [sector_shift] at hL
    exact StringsIX.Thermo.lower hd (by positivity) hL
      ((pressure_rate b Δ (s L).val (hc (s L))).2 L h₀)
      (abs_le.mpr (s L).property) (hz _ (s L).property)
  exact ⟨z,he,fun u => le_of_tendsto_of_tendsto he (lim u) (fixed_upper b Δ u hp)⟩

#print axioms fixed_positive
#print axioms fixed_exists
end XXZ.AnnalsGibbs.Gibbs.Bond
end
