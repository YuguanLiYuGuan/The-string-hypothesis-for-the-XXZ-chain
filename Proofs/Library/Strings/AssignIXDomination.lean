import StringsIX.AssignIXExhaust

/-! A bound on a single weighted test by the total unassigned mass.
The comparison is pointwise before summation, so a short row cannot
compensate for a deficit in a different row. -/
noncomputable section
namespace XXZ.StringsIX.Assign
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set LineMeasures.Cylinder
open scoped Classical Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 790000
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "Sph" => OnePoint ℂ


variable {X : Type} {a b f : X → ℝ} {A B C : ℝ}

theorem bounded_test {x : ℝ} (ha : 0 ≤ x) (y : ℝ) (hy : ‖y‖ ≤ C) :
    ‖x * y‖ ≤ x * C := by
  rw [norm_mul,Real.norm_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left hy ha

theorem test_difference (ha : HasSum a A) (hb : HasSum b B)
    (h : ∀ i, b i ≤ a i) (hb₀ : ∀ i, 0 ≤ b i)
    (hc : ∀ i, ‖f i‖ ≤ C) :
    ‖(∑' i, a i * f i) - ∑' i, b i * f i‖ ≤ (A-B)*C := by
  have hu : Summable (fun i => a i * f i) :=
    Summable.of_norm_bounded (ha.mul_right C).summable fun i =>
      bounded_test ((hb₀ i).trans (h i)) _ (hc i)
  have hv : Summable (fun i => b i * f i) :=
    Summable.of_norm_bounded (hb.mul_right C).summable fun i =>
      bounded_test (hb₀ i) _ (hc i)
  rw [← hu.tsum_sub hv]
  have hx := (ha.sub hb).mul_right C
  apply (norm_tsum_le_tsum_norm (hu.sub hv).norm).trans
  rw [← hx.tsum_eq]
  apply (hu.sub hv).norm.tsum_le_tsum _ hx.summable
  intro i
  rw [← sub_mul]
  exact bounded_test (sub_nonneg.mpr (h i)) _ (hc i)

#print axioms bounded_test
#print axioms test_difference
end XXZ.StringsIX.Assign
end
