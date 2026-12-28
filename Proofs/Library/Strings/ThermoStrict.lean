import StringsIX.ThermoRatio
import StringsIX.ThermoGap
import StringsIX.SlopeIXTilt

/-! To rule out a linear segment we can test the two extreme spin words.
Their absolute masses can be arbitrarily small. Only the ratio matters. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open XXZ.StringsIX.Thermo XXZ.StringsIX.SlopeIX Real Bethe
set_option maxHeartbeats 1200000
variable {b Δ z u C : ℝ} {n : ℕ}

theorem tilt_bound (hp : Control (spinLaw b Δ z) C) (hq : Control (spinLaw b Δ u) C)
    (hn : 0 < n) (x : Word n) (hh : pressure b Δ z + pressure b Δ u ≤
      2*pressure b Δ ((z+u)/2)) :
    exp ((z-u)*moment x-freeLog b z Δ n+freeLog b u Δ n) < 4*C^3*C^3 := by
  by_contra! h
  have he : 4*C^3*C^3 * spinLaw b Δ u n x ≤ spinLaw b Δ z n x := by
    rw [prob_change b Δ u z x,mul_comm _ (spinLaw b Δ u n x)]
    exact mul_le_mul_of_nonneg_left h (hq.nonneg _ _)
  obtain ⟨A,r,hr,hr',hu,hv⟩ := one_event hp (prob_pos b Δ z n x) he
  have hh' := (separated_gap hp hq hn hu hv hr').trans
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hh))
  linarith

theorem midpoint_lt (b Δ : ℝ) (hu : z < u) :
    2*pressure b Δ ((z+u)/2) < pressure b Δ z + pressure b Δ u := by
  let C := max (16*size b z Δ) (16*size b u Δ)
  let c := cutPrice C
  have hp := law_control b Δ z (show 16*size b z Δ ≤ C from le_max_left ..)
  have hq := law_control b Δ u (show 16*size b u Δ ≤ C from le_max_right ..)
  have hc : 0 < c := hp.pos
  let R := (4*c^3*c^3)^2
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (log R/(u-z)))
  obtain ⟨hn₀,hn₁⟩ := max_lt_iff.mp hn
  have hn' : 0 < n := by exact_mod_cast hn₀
  by_contra! he
  have he' : pressure b Δ u + pressure b Δ z ≤ 2*pressure b Δ ((u+z)/2) := by
    rw [add_comm u z, add_comm]; exact he
  have h₁ := tilt_bound hp hq hn' (fun _ => false) he
  have h₂ := tilt_bound hq hp hn' (fun _ => true) he'
  have hh := mul_lt_mul_of_pos h₁ h₂ (exp_pos _)
    ((exp_pos _).trans h₂)
  rw [←exp_add, ←sq] at hh
  simp [moment,numberDown] at hh
  have hr : R < exp ((n:ℝ)*(u-z)) :=
    (Real.log_lt_log_iff hR (exp_pos _)).mp (by
      rw [Real.log_exp]; exact (div_lt_iff₀ (by linarith)).mp hn₁)
  have h' := Real.exp_lt_exp.mp (hh.trans hr)
  linarith

theorem pressure_strict (b Δ : ℝ) : StrictMidpoint (pressure b Δ) := by
  apply strictMidpoint_iff.mpr
  intro z u h
  rcases lt_or_gt_of_ne h with ht|ht
  · exact midpoint_lt b Δ ht
  · rw [add_comm z u, add_comm (pressure b Δ z)]
    exact midpoint_lt b Δ ht

#print axioms pressure_strict
end XXZ.AnnalsGibbs.Gibbs.Bond
end
