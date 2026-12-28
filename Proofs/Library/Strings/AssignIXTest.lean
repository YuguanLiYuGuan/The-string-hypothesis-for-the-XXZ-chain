import StringsIX.AssignIXDomination
import StringsIX.AssignIXQuadrature
import StringsIX.AssignIXFloors

/-! Bounded continuous tests for each separate row. All types and
intervals share one deterministic occupancy budget. -/
noncomputable section
namespace XXZ.StringsIX.Assign
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set LineMeasures.Cylinder
open scoped Classical Topology BoundedContinuousFunction
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 790000
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "Sph" => OnePoint ℂ

variable {J : Type} {l : J → ℕ} {m : J → Measure Base}
    [∀ j, IsFiniteMeasure (m j)] {D : Set ℝ} {η ν factor : ℝ}
open XXZ.Annals.Matching XXZ.Annals.Matching.Layout LineMeasures
open XXZ.StringsIX.Resonance.Opp.Absolute
variable {u : J → Angle} {a : Angle} {F : Finset (J × ℤ)}

namespace Plans
variable (p : Plans u a l m D factor ν)

def test (n : ℕ) (j : J) (f : ℝ →ᵇ ℝ) (g : J × ℤ) :=
  if g.1 = j then f (middle (p.mesh n) g.2) else 0

theorem test_norm (n : ℕ) (j : J) (f : ℝ →ᵇ ℝ) (g : J × ℤ) :
    ‖p.test n j f g‖ ≤ ‖f‖ := by
  unfold test
  split
  · exact f.norm_coe_le_norm _
  simp

variable [∀ j, NullSingletonClass (m j)]
theorem midpoint_test
    (hν : HasSum (fun j => (l j:ℝ) * (factor * (m j).real (Subtype.val ⁻¹' D))) ν)
    (n : ℕ) (j : J) (f : ℝ →ᵇ ℝ) :
    ∑' g, amount l m D (p.mesh n) factor g * p.test n j f g =
      l j * (factor * ∫ x in (Subtype.val ⁻¹' D : Set Base), f (quant (p.mesh n) x) ∂m j) := by
  have he := (p.rad n).trans (p.small n)
  have h := amount_sum p.pos p.region he hν
  have hs : Summable (fun g => amount l m D (p.mesh n) factor g * p.test n j f g) :=
    Summable.of_norm_bounded (h.mul_right ‖f‖).summable (fun g =>
      bounded_test (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg p.pos.le measureReal_nonneg))
        _ (p.test_norm n j f g))
  rw [hs.tsum_prod,tsum_eq_single j]
  · have ht := (((quadrature (m j) p.region he f).mul_left factor).mul_left (l j:ℝ)).tsum_eq
    simp only [amount,test,quota,ite_true,mul_assoc]
    exact ht
  intro i hi
  simp [test,hi]

theorem selection_error
    (hν : HasSum (fun j => (l j:ℝ) * (factor * (m j).real (Subtype.val ⁻¹' D))) ν)
    (n L : ℕ) (j : J) (f : ℝ →ᵇ ℝ) :
    ‖(l j:ℝ) * (factor * ∫ x in (Subtype.val ⁻¹' D : Set Base),
          f (quant (p.mesh n) x) ∂m j) -
      ∑' g, p.used n L g * p.test n j f g‖ ≤
      (ν - (requested p.layout p.mesh n L:ℝ) / L) * ‖f‖ := by
  rw [← p.midpoint_test hν]
  refine test_difference (amount_sum p.pos p.region ((p.rad n).trans (p.small n)) hν)
    (p.used_total n L) ?_ ?_ (p.test_norm n j f)
  · exact fun g => mul_le_mul_of_nonneg_left (p.centres_bound n L g).2 (by positivity)
  exact fun g => mul_nonneg (Nat.cast_nonneg _) (p.centres_bound n L g).1

#print axioms test_norm
#print axioms midpoint_test
#print axioms selection_error
end Plans
end XXZ.StringsIX.Assign
end
