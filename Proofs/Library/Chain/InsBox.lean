import InsPath
import BondBoxes
import BatchShuffle

/-! Use the BondBoxes coordinates without imposing zero flux. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace XXZ.AnnalsGibbs.Original.UnrestrictedRecord
open Batch
variable {n L : ℕ}

def vacuum := ofBalanced empty

def packOne (σ : Fin n → Bool) (t : Fin n → ℝ) : UnrestrictedRecord :=
  if ht : t ∈ region n then fromOrdered σ ⟨t,ht⟩ else vacuum

theorem packOne_measurable (σ : Fin n → Bool) : Measurable (packOne σ) :=
  (measurable_ordered σ).dite (g := fun _ => vacuum) measurable_const (show MeasurableSet (region n) from EventTimes.measurable_ordered (· < ·))

def part (σ : Fin n → Bool) : Measure UnrestrictedRecord :=
  (volume.restrict (region n)).map (packOne σ)

theorem part_eq (σ : Fin n → Bool) :
    part σ = (volume.comap (Subtype.val : region n → Fin n → ℝ)).map (fromOrdered σ) := by
  rw [part, ← map_comap_subtype_coe (show MeasurableSet (region n) from EventTimes.measurable_ordered (· < ·)),
    Measure.map_map (packOne_measurable σ) measurable_subtype_coe]
  congr 1
  funext t
  simp [packOne,t.property]

theorem law_apply (A : Set UnrestrictedRecord) (ha : MeasurableSet A) :
    law A = ∑' n, ∑' σ : Fin n → Bool, part σ A := by
  simp only [law,Measure.sum_apply _ ha,part_eq]

variable {ℓ : Fin L → ℕ}

theorem block_iff (u : Slot ℓ → ℝ) :
    u ∈ block ℓ ↔ ∀ i, Batch.times i u ∈ region (ℓ i) := by
  simp only [block,mem_ofPred_eq,region,EventTimes.ordered,Batch.times,StrictMono]


def pack (σ : Slot ℓ → Bool) (u : Slot ℓ → ℝ) : Fin L → UnrestrictedRecord :=
  fun i => packOne (loc σ i) (Batch.times i u)

theorem packed (σ : Slot ℓ → Bool) {u : Slot ℓ → ℝ} (hu : u ∈ block ℓ) (i : Fin L) :
    (pack σ u i).events = List.ofFn fun j => (u ⟨i,j⟩,σ ⟨i,j⟩) := by
  rw [pack,packOne,dite_eq_left ((block_iff u).mp hu i)]
  rfl

theorem pack_meas (σ : Slot ℓ → Bool) : Measurable (pack σ) :=
  Measurable.of_eval fun i => (packOne_measurable _).comp (times_meas i)

def chart (σ : Slot ℓ → Bool) : Measure (Fin L → UnrestrictedRecord) :=
  (volume.restrict (block ℓ)).map (pack σ)

theorem chart_apply (σ : Slot ℓ → Bool) (A : Fin L → Set UnrestrictedRecord)
    (hA : ∀ i, MeasurableSet (A i)) :
    chart σ (univ.pi A) = ∏ i, part (loc σ i) (A i) := by
  have hm := MeasurableSet.pi countable_univ (fun i _ => hA i)
  have ht := (pack_meas σ) hm
  rw [chart, Measure.map_apply (pack_meas σ) hm, Measure.restrict_apply ht,
      unc_vol ℓ, Measure.map_apply (unc_meas ℓ) (ht.inter (measurable_block ℓ))]
  have he : unc ℓ ⁻¹' (pack σ ⁻¹' univ.pi A ∩ block ℓ) =
      univ.pi fun i => packOne (loc σ i) ⁻¹' A i ∩ region (ℓ i) := by
    ext t
    simp [Set.mem_pi, pack,block_iff,forall_and]
    rfl
  rw [he,volume_pi_pi]
  exact Finset.prod_congr rfl fun i _ => by
    rw [part,Measure.map_apply (packOne_measurable _) (hA i),
      Measure.restrict_apply (packOne_measurable _ (hA i))]

theorem chart_sum (L : ℕ) :
    Measure.pi (fun _ : Fin L => law) =
      Measure.sum (fun ℓ : Fin L → ℕ => Measure.sum (fun σ : Slot ℓ → Bool => chart σ)) := by
  apply Measure.pi_eq
  intro A ha
  have hm := MeasurableSet.pi countable_univ (fun i _ => ha i)
  simp only [Measure.sum_apply _ hm,chart_apply _ _ ha, law_apply _ (ha _)]
  rw [distribute (α := fun _ => ℕ)]
  refine tsum_congr fun ℓ => ?_
  rw [distribute (α := fun i => Fin (ℓ i) → Bool)]
  exact (Equiv.piCurry (fun i (_ : Fin (ℓ i)) => Bool)).tsum_eq
    (fun v => ∏ i, part (v i) (A i))

end XXZ.AnnalsGibbs.Original.UnrestrictedRecord
end
