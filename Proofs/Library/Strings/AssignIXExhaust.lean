import StringsIX.AssignIXBins

/-! Only the total physical string mass is used to choose finitely many
pairs (type, cell). This avoids a simultaneous truncation in all types. -/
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

variable {J : Type} {l : J → ℕ} {m : J → Measure Base}
    [∀ j, IsFiniteMeasure (m j)] {D : Set ℝ} {η ν factor : ℝ}


def quota (m : J → Measure Base) (D : Set ℝ) (η factor : ℝ) (g : J × ℤ) :=
  factor * (m g.1).real (segment D η g.2)

def amount (l : J → ℕ) (m : J → Measure Base) (D : Set ℝ) (η factor : ℝ) (g : J × ℤ) :=
  (l g.1:ℝ) * quota m D η factor g

theorem amount_sum [∀ j, NullSingletonClass (m j)] (hf : 0 < factor)
    (hd : IsOpen D) (he : 0 < η)
    (hν : HasSum (fun j => (l j:ℝ) * (factor * (m j).real (Subtype.val ⁻¹' D))) ν) :
    HasSum (amount l m D η factor) ν := by
  have hj (j : J) : HasSum (fun k => amount l m D η factor (j,k))
      ((l j:ℝ) * (factor * (m j).real (Subtype.val ⁻¹' D))) :=
    ((cell_sum_measure (m j) he hd).mul_left factor).mul_left _
  have ht : HasSum (fun j => ∑' k, amount l m D η factor (j,k)) ν := by
    simp_rw [fun j => (hj j).tsum_eq]
    exact hν
  have hh : 0 ≤ amount l m D η factor :=
    fun g => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hf.le measureReal_nonneg)
  have hs := (summable_prod_of_nonneg hh).mpr ⟨fun j => (hj j).summable,ht.summable⟩
  rw [← ht.tsum_eq,← hs.tsum_prod]
  exact hs.hasSum

theorem exhaust [∀ j, NullSingletonClass (m j)] (hf : 0 < factor)
    (hd : IsOpen D) (he : 0 < η)
    (hν : HasSum (fun j => (l j:ℝ) * (factor * (m j).real (Subtype.val ⁻¹' D))) ν) :
    ∃ F : Finset (J × ℤ), ν-η < ∑ g ∈ F, amount l m D η factor g ∧
      (∑ g ∈ F, amount l m D η factor g) ≤ ν := by
  have h := amount_sum hf hd he hν
  obtain ⟨F,hF⟩ := (h.eventually (lt_mem_nhds (sub_lt_self _ he))).exists
  exact ⟨F,hF,(h.summable.sum_le_tsum _ (fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hf.le measureReal_nonneg))).trans_eq h.tsum_eq⟩

#print axioms amount_sum
#print axioms exhaust
end XXZ.StringsIX.Assign
end
