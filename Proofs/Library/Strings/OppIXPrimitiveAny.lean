import StringsIX.OppIXPrimitiveModel
import StringsIX.ThermoEnsemble
import AnnalsGibbs.OpEqResult
import AnnalsGibbs.OpEqPeriodic

/-! Analytic data at arbitrary real fields. The limit d does not
depend on the auxiliary choice of sector sequence or joint basis.
For this purpose only, use one fixed-angle basis and the integer
part of the physical density times L. No analytic selection is needed. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Primitive
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 360000


open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Inversion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Spin.MetricForm Spin.MetricForm.Line
open Reorder Reorder.Fusion Reorder.Fusion.Selection WithLp Q.Generic
open Resonance.Model Resonance.Opp.General

variable {m : ℕ → ℕ} [∀ L, Nonempty (Sector L (m L))]
  {V : ∀ L, Frame L (m L)} {f : Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {M : ℕ} {phaseBit periodic : Bool} {b z ν t a g δ : ℝ}


open XXZ.StringsIX.SplitIX


theorem fixed_exists (per : Bool) (L N : ℕ) (t a g : ℝ) :
    ∃ (B : Frame L N) (τ : Values L N) (u : Coeff L N),
      Fixed per L N t a g B τ u := by
  cases per
  · obtain ⟨B,τ,h⟩ := ABA.Open.open_basis_TQ N (List.nodup_finRange L)
      (fun j => List.mem_finRange j) t a g
    choose u hu using fun i => (h i).2.2
    exact ⟨B,τ,u,fun i => ⟨(h i).1,hu i⟩⟩
  obtain ⟨B,τ,h⟩ := ABA.periodic_basis_TQ N (l:=ABA.Energy.chain L)
    (List.nodup_reverse.mpr (List.nodup_finRange L)) (by simp [ABA.Energy.chain]) t a
  choose u hu using fun i => (h i).2.2
  exact ⟨B,τ,u,fun i => ⟨(h i).1,hu i⟩⟩

theorem sectors (b z Δ : ℝ) :
    ∃ m : ℕ → ℕ, (∀ L, m L ≤ L) ∧
      Tendsto (fun L => (m L:ℝ)/L) atTop (𝓝 (thermalDensity b Δ z)) := by
  obtain ⟨ha,hb⟩ := thermal_interior b Δ z
  refine ⟨fun L => ⌊thermalDensity b Δ z * L⌋₊,fun L => ?_,?_⟩
  · exact Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) hb.le)
  exact (tendsto_nat_floor_mul_div_atTop ha.le).comp tendsto_natCast_atTop_atTop

theorem all_fields (ht' : 0 ≤ t)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (Line.phase phaseBit) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|)
    (hu : uniformBulk b z (Real.cos t))
    (hδ : 0 < δ) :
    Data δ (centred M (interior_of_strip hp) phaseBit b z) := by
  obtain ⟨k,hk,hν⟩ := sectors b z (Real.cos t)
  let _ : ∀ L, Nonempty (Sector L (k L)) := fun L => sector_index_nonempty (hk L)
  choose B τ u h using fun L => fixed_exists true L (k L) t 0 0
  have hr := thermal_interior b (Real.cos t) z
  have hd' : HasDerivAt (pressure b (Real.cos t))
      (thermalDensity b (Real.cos t) z - 1/2) z := by
    rw [thermalDensity,add_sub_cancel_right]
    exact (pressure_diff _ _ z).hasDerivAt
  exact strict_data ht' h hk hp hd hu hr.1 hr.2 hν hd' hδ

theorem all_midlines (ht' : 0 ≤ t)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (Line.phase phaseBit) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|)
    (hu : uniformBulk b z (Real.cos t))
    (hδ : 0 < δ) {x : ℝ} (hx : x ≠ 0) :
    (dLimit M (interior_of_strip hp) b z (shift (Line.phase phaseBit) x)).re = 0 :=
  (all_fields ht' hp hd hu hδ).mid x hx

variable {c : Model}

theorem model_data (hs : c.strip) (hu : uniformBulk b z (Real.cos c.t)) :
    Data (Real.pi/c.s) (field hs b z) :=
  all_fields (angle_nonneg c.two_le c.hp) (terminal_sign c.two_le hs.1 c.hp)
    (terminal_distance c.two_le hs.1 c.hp) hu (width_pos c.two_le)

theorem model_gradient (hs : c.strip) (hu : uniformBulk b z (Real.cos c.t)) :
    XXZ.StringsIX.Odd.grad (correction hs b z) c.w = -hs.meanOpp b z ∧
    XXZ.StringsIX.Odd.grad (potential hs b z) c.w = c.jSite - hs.meanOpp b z :=
  ⟨(correction_direction hs (model_data hs hu)).gradient,
    (potential_direction hs (model_data hs hu)).gradient⟩

theorem model_gradient_zero (hs : c.strip) (z : ℝ) :
    XXZ.StringsIX.Odd.grad (correction hs 0 z) c.w = -hs.meanOpp 0 z ∧
    XXZ.StringsIX.Odd.grad (potential hs 0 z) c.w = c.jSite - hs.meanOpp 0 z :=
  model_gradient hs (Resonance.Model.bulk_zero _ _)

theorem model_gradient_cited (hs : c.strip) (b z : ℝ)
    (hc : BergamaschiChen (linkTemperature b z (Real.cos c.t))) :
    XXZ.StringsIX.Odd.grad (correction hs b z) c.w = -hs.meanOpp b z ∧
    XXZ.StringsIX.Odd.grad (potential hs b z) c.w = c.jSite - hs.meanOpp b z :=
  model_gradient hs (bulk_cited_at hc)

#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.fixed_exists
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.sectors
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.all_fields
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.all_midlines
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.model_data
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.model_gradient
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.model_gradient_zero
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.model_gradient_cited
end XXZ.StringsIX.Resonance.Opp.Primitive
end
