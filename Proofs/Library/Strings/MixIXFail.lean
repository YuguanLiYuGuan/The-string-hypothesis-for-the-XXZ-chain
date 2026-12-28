import StringsIX.MixIXWeights

/-! The physical full failure probability has the correct spin reversal
in every sector. It is bounded by two separate minority-sector failures,
allowing the two events to be different. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Absolute
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 960000

open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Q.Generic
open Segment.Plane Prob Model MeasureTheory Selection Selection.Joint
open Resonance.Opp.General Resonance.Opp.Primitive
open scoped Classical
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "Cylinder" => Segment.Plane.Point
local notation "coord" => Segment.Plane.spectral
local notation "Root" => Selection.Point

variable {c : Model} {w : ℂ} {b z t : ℝ} {s p : ℕ}
  {ρ : FiniteMeasure (OnePoint ℂ)}

open Selection.Joint.Laplace
variable {ν : ℝ} {m : (L : ℕ) → Fin (L+1)}
local notation "Lst" => Route.last

variable {a g φ : ℝ} {G : Frames false c.t a g} {P : Frames true c.t φ 0}


open Ensemble AnnalsGibbs.Gibbs
variable {per : Bool} {Q : Frames per t a g} {Δ A C H : ℝ}


theorem combined_fail (S : Set (Sigma Index)) (L : ℕ) :
    Prob.fail (combined Q b Δ z A C H) S L =
      ∑ k ∈ Finset.range (L+1), thermalWeights b Δ z A C H per L k *
        sectorLoss Q b S L (fewer L k) := by
  rw [← reduced_sum, Prob.fail,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  simp only [combined,sectorLoss,Finset.mul_sum,mul_ite,mul_zero]

theorem combined_weak (hν : ν ≤ 1/2)
    (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
    (h : ∀ U ∈ 𝓝 ρ, Vanishes ν (miss Q b U)) :
    Tendsto (roots Q) (large (combined Q b Δ z A C H)) (𝓝 ρ) := by
  intro U hU
  have hv := h U hU
  have ha := spliced b Δ z A C H per hν hz
    (sectorLoss_unit Q (roots Q ⁻¹' U) b) (sectorLoss_unit Q (roots Q ⁻¹' U) b) hv hv
  change Tendsto (fun L => Prob.fail (combined Q b Δ z A C H) (roots Q ⁻¹' U) L)
    atTop (𝓝 0)
  simp only [Splice,ite_self,miss] at ha
  simp_rw [combined_fail]
  exact ha

theorem full_good {a' g' : ℝ} {R : Frames per t a' g'}
    {E F : Set (Sigma Index)}
    (he : E ∈ large (combined Q b Δ z A C H))
    (hf : F ∈ large (combined R b Δ z A C H)) :
    Tendsto (fullLoss b Δ z A C H per (sectorLoss Q b E) (sectorLoss R b F))
      atTop (𝓝 0) := by
  change Tendsto (Prob.fail (combined Q b Δ z A C H) E) atTop (𝓝 0) at he
  change Tendsto (Prob.fail (combined R b Δ z A C H) F) atTop (𝓝 0) at hf
  have hh := he.add hf
  rw [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh ?_ ?_
  · intro L
    apply Finset.sum_nonneg
    intro k _
    refine mul_nonneg (mass_nonneg (exponent_self _ _ _ _ _ _ _ _) _) ?_
    unfold Splice
    split <;> exact (sectorLoss_unit _ _ _ _ _).1
  intro L
  dsimp only [fullLoss]
  rw [combined_fail,combined_fail,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg (exponent_self _ _ _ _ _ _ _ _) _)
  unfold Splice
  split
  · exact le_add_of_nonneg_right (sectorLoss_unit _ _ _ _ _).1
  exact le_add_of_nonneg_left (sectorLoss_unit _ _ _ _ _).1

#print axioms combined_fail
#print axioms combined_weak
#print axioms full_good
end XXZ.StringsIX.Resonance.Opp.Absolute
end
