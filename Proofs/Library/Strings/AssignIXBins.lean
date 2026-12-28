import StringsIX.LineIXChart
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Countable intervals on either real half. The origin and reflection
boundary are never silently assigned to a string centre. -/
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

variable {D : Set ℝ} {η : ℝ}
def cell (D : Set ℝ) (η : ℝ) (k : ℤ) := D ∩ (fun x => x/η) ⁻¹' Ioo (k:ℝ) (k+1)
def segment (D : Set ℝ) (η : ℝ) (k : ℤ) : Set Base := Subtype.val ⁻¹' cell D η k
def middle (η : ℝ) (k : ℤ) := (k+1/2:ℝ)*η

theorem cell_open (hd : IsOpen D) (k : ℤ) :
    IsOpen (cell D η k) :=
  hd.inter (isOpen_Ioo.preimage (continuous_id.div_const _))

theorem cell_unique (i j : ℤ) (x : ℝ) (hx : x ∈ cell D η i)
    (hy : x ∈ cell D η j) : i = j := by
  exact ((Int.floor_eq_iff.mpr ⟨hx.2.1.le,hx.2.2⟩ : ⌊x/η⌋ = i).symm.trans
    (Int.floor_eq_iff.mpr ⟨hy.2.1.le,hy.2.2⟩))

theorem middle_bound {k : ℤ} {x : ℝ} (he : 0 < η) (hx : x ∈ cell D η k) :
    |x - middle η k| < η/2 := by
  have ha := (lt_div_iff₀ he).mp hx.2.1
  have hb := (div_lt_iff₀ he).mp hx.2.2
  unfold middle
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem no_grid_point (m : Measure Base) [NullSingletonClass m] (he : 0 < η) :
    ∀ᵐ x ∂m, ∀ k : ℤ, (k:ℝ) ≠ x.val/η := by
  apply ae_all_iff.mpr
  intro k
  apply ae_iff.mpr
  apply Set.Subsingleton.measure_zero
  intro x hx y hy
  change ¬ ((k:ℝ) ≠ x.val/η) at hx
  change ¬ ((k:ℝ) ≠ y.val/η) at hy
  exact Subtype.ext ((div_left_inj' he.ne').mp
    ((not_ne_iff.mp hx).symm.trans (not_ne_iff.mp hy)))

theorem cell_sum_measure (m : Measure Base) [NullSingletonClass m] [IsFiniteMeasure m]
    (he : 0 < η) (hd : IsOpen D) :
    HasSum (fun k : ℤ => m.real (segment D η k)) (m.real (Subtype.val ⁻¹' D)) := by
  have ha : (⋃ k : ℤ, segment D η k) =ᵐ[m] Subtype.val ⁻¹' D := by
    filter_upwards [no_grid_point m he] with x hx
    change x ∈ (⋃ k : ℤ, segment D η k) ↔ x ∈ Subtype.val ⁻¹' D
    exact ⟨fun h => by
        obtain ⟨k,hk⟩ := mem_iUnion.mp h
        exact hk.1,
      fun h => mem_iUnion.mpr ⟨⌊x.val/η⌋,h,
        lt_of_le_of_ne (Int.floor_le _) (hx _),Int.lt_floor_add_one _⟩⟩
  have hp : Pairwise (fun i j => Disjoint (segment D η i) (segment D η j)) :=
    fun i j hij => Set.disjoint_left.mpr fun x hi hj => hij (cell_unique i j x.val hi hj)
  have hb : ∑' k : ℤ, m (segment D η k) = m (Subtype.val ⁻¹' D) :=
    (measure_iUnion hp (fun k =>
      ((cell_open hd k).preimage continuous_subtype_val).measurableSet)).symm.trans
        (measure_congr ha)
  have hs : (∑' k : ℤ, m (segment D η k)) ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top _ _) hb.le
  have h := (ENNReal.summable_toReal hs).hasSum
  rw [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _),hb] at h
  exact h

#print axioms cell_open
#print axioms cell_unique
#print axioms middle_bound
#print axioms no_grid_point
#print axioms cell_sum_measure
end XXZ.StringsIX.Assign
end
