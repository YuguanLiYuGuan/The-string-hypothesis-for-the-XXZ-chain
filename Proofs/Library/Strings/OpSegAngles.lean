import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Tactic.Abel

/-! Ties on an irrational orbit have Haar measure zero. The two
possibilities for equal distance to zero are equality or reflection.
The latter would force a prescribed value of twice the angle. -/
noncomputable section
namespace XXZ.StringsIX.Segment
open MeasureTheory MeasureTheory.Measure
set_option maxHeartbeats 1150000
variable {p : ℝ}

theorem norm_eq_on_circle {x y : AddCircle p} (h : ‖x‖ = ‖y‖) : x = y ∨ x = -y := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk_surjective y
  have he (t : ℝ) : ((t - round (p⁻¹*t)*p : ℝ) : AddCircle p) = (t : AddCircle p) := by
    rw [AddCircle.coe_sub,← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,smul_zero,
      sub_zero]
  change ‖(u : AddCircle p)‖ = ‖(v : AddCircle p)‖ at h
  rw [AddCircle.norm_eq,AddCircle.norm_eq,abs_eq_abs] at h
  rcases h with h | h
  · exact Or.inl (by simpa only [he] using congrArg (fun t : ℝ => (t : AddCircle p)) h)
  · right
    simpa only [AddCircle.coe_neg,he] using congrArg (fun t : ℝ => (t : AddCircle p)) h

variable [hp : Fact (0 < p)] (ν : Measure (AddCircle p)) [ν.IsAddHaarMeasure]

theorem ae_no_reflection (a : AddCircle p) :
    ∀ᵐ θ ∂ν, ∀ i j : ℤ, θ+i • a ≠ -(θ+j • a) := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  have he := (measurePreserving_zsmul ν (show (2:ℤ) ≠ 0 by decide)).quasiMeasurePreserving.ae
    (ν.ae_ne (-(i • a + j • a)))
  filter_upwards [he] with θ h
  intro hh
  apply h
  change (2:ℤ) • θ = -(i • a + j • a)
  rw [show (2:ℤ) • θ = θ+θ by rw [← one_add_one_eq_two,add_smul,one_smul]]
  calc
    θ+θ = (θ+i • a)+θ-i • a := by abel
    _ = -(i • a + j • a) := by rw [hh]; abel

theorem ae_distinct_angles {a : ℝ} (ha : Irrational (a/p)) :
    ∀ᵐ θ ∂ν, Function.Injective (fun i : ℤ => ‖θ+i • (a : AddCircle p)‖) ∧
      ∀ i : ℤ, ‖θ+i • (a : AddCircle p)‖ < ‖((p/2:ℝ) : AddCircle p)‖ := by
  have ho : addOrderOf (a : AddCircle p) = 0 :=
    AddCircle.denseRange_zsmul_iff.mp (AddCircle.denseRange_zsmul_coe_iff.mpr ha)
  filter_upwards [ae_no_reflection ν (a : AddCircle p)] with θ h
  refine ⟨fun i j hij => ?_,fun i => ?_⟩
  · have he := (norm_eq_on_circle hij).resolve_right (h i j)
    have hd := addOrderOf_dvd_sub_iff_zsmul_eq_zsmul.mpr (add_left_cancel he)
    rw [ho,Nat.cast_zero,zero_dvd_iff,sub_eq_zero] at hd
    exact hd
  · have hle : ‖θ+i • (a : AddCircle p)‖ ≤ ‖((p/2:ℝ) : AddCircle p)‖ := by
      rw [AddCircle.norm_half_period_eq]
      exact AddCircle.norm_le_half_period p hp.out.ne'
    apply hle.lt_of_ne
    intro he
    have hhalf : ((p/2:ℝ) : AddCircle p) = -((p/2:ℝ) : AddCircle p) := by
      rw [← add_eq_zero_iff_eq_neg,← AddCircle.coe_add,add_halves,AddCircle.coe_period]
    apply h i i
    have hx := norm_eq_on_circle he
    rw [← hhalf] at hx
    rw [hx.elim id id]
    exact hhalf

#print axioms XXZ.StringsIX.Segment.norm_eq_on_circle
#print axioms XXZ.StringsIX.Segment.ae_no_reflection
#print axioms XXZ.StringsIX.Segment.ae_distinct_angles
end XXZ.StringsIX.Segment
end
