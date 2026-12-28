import Batch
import Shuffle

/-! Number all slots by any bijection b. This transports the order
within a bond to a relation on Fin k, to which EventTimes.shuffle applies.
The resulting sum over order-preserving bijections is independent of b. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace XXZ.AnnalsGibbs.Original.Batch

variable {L k : ℕ}

def block (ℓ : Fin L → ℕ) : Set (Slot ℓ → ℝ) :=
  {u | ∀ i, (∀ j, u ⟨i,j⟩ ∈ Ioo (0 : ℝ) 1) ∧ StrictMono (fun j => u ⟨i,j⟩)}

variable {ℓ : Fin L → ℕ}

theorem measurable_block (ℓ : Fin L → ℕ) : MeasurableSet (block ℓ) := by
  simp only [block, StrictMono, Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.inter
    (MeasurableSet.iInter fun j => measurable_pi_apply (⟨i,j⟩ : Slot ℓ) measurableSet_Ioo) ?_
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun j' => ?_
  exact MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_pi_apply (⟨i,j⟩ : Slot ℓ)) (measurable_pi_apply (⟨i,j'⟩ : Slot ℓ))

private def coords (b : Fin k ≃ Slot ℓ) : (Fin k → ℝ) ≃ᵐ (Slot ℓ → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : Slot ℓ => ℝ) b

private theorem coords_apply (b : Fin k ≃ Slot ℓ) (t : Fin k → ℝ) :
    coords b t = t ∘ b.symm := by
  funext i
  unfold coords
  rw [MeasurableEquiv.coe_piCongrLeft]
  exact (show Equiv.piCongrLeft (fun _ : Slot ℓ => ℝ) b t i = t (b.symm i) by
    simpa using Equiv.piCongrLeft_apply_apply (fun _ : Slot ℓ => ℝ) b t (b.symm i))

private def within (b : Fin k ≃ Slot ℓ) (x y : Fin k) : Prop :=
  ∃ (i : Fin L) (j j' : Fin (ℓ i)),
    j < j' ∧ b.symm ⟨i,j⟩ = x ∧ b.symm ⟨i,j'⟩ = y

private theorem preserves_iff (b : Fin k ≃ Slot ℓ) (p : Equiv.Perm (Fin k)) :
    EventTimes.preserves (within b) p ↔ Ordered (p.trans b) := by
  constructor
  · intro h i j j' hj
    exact h _ _ ⟨i,j,j',hj,rfl,rfl⟩
  · rintro h _ _ ⟨i,j,j',hj,rfl,rfl⟩
    exact h i j j' hj

private theorem preimage_block (b : Fin k ≃ Slot ℓ) :
    coords b ⁻¹' block ℓ = EventTimes.ordered (within b) := by
  ext t
  rw [mem_preimage, coords_apply]
  constructor
  · intro h
    refine ⟨fun j => ?_,?_⟩
    · have hj := (h (b j).1).1 (b j).2
      change t (b.symm (b j)) ∈ Ioo (0 : ℝ) 1 at hj
      simpa using hj
    · rintro _ _ ⟨i,j,j',hj,rfl,rfl⟩
      exact (h i).2 hj
  · intro h i
    exact ⟨fun _ => h.1 _, fun {j j'} hj => h.2 _ _ ⟨i,j,j',hj,rfl,rfl⟩⟩

/-- For each admissible interleaving there is one integral over the ordered
times. No factor counting permutations is needed, even for empty bonds. -/
theorem shuffle_slot (hl : ∑ i, ℓ i = k) (F : (Slot ℓ → ℝ) → ℝ≥0∞) :
    (∫⁻ u in block ℓ, F u) = ∑' e : {e : Fin k ≃ Slot ℓ // Ordered e},
      ∫⁻ t in EventTimes.ordered (· < ·), F (t ∘ e.val.symm) := by
  let b : Fin k ≃ Slot ℓ := Fintype.equivOfCardEq (by simp [Slot,Fintype.card_sigma,hl])
  have hb : MeasurePreserving (coords b) volume volume :=
    volume_measurePreserving_piCongrLeft _ _
  let G (e : Fin k ≃ Slot ℓ) := ∫⁻ t in EventTimes.ordered (· < ·), F (t ∘ e.symm)
  let s : Set (Fin k ≃ Slot ℓ) := {e | Ordered e}
  change _ = ∑' e : s, G e
  rw [← hb.setLIntegral_comp_preimage_emb (coords b).measurableEmbedding,
    preimage_block, EventTimes.shuffle, tsum_subtype s G,
    ← ((Equiv.refl (Fin k)).equivCongr b).tsum_eq, tsum_fintype]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Equiv.equivCongr_refl_left]
  split
  · rename_i hp
    rw [Set.indicator_of_mem (show p.trans b ∈ s from (preserves_iff b p).mp hp)]
    simp_rw [coords_apply]
    rfl
  · rename_i hp
    exact (Set.indicator_of_notMem (show p.trans b ∉ s from mt (preserves_iff b p).mpr hp) G).symm

end XXZ.AnnalsGibbs.Original.Batch
