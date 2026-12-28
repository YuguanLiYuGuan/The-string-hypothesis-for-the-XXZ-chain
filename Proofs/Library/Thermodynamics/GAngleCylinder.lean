import XXZ.PhaseFourGAngleMass

/-! The candidate finite measure on the cylinder in Step 70 (2).
Each member has its own pushforward, so coincident angles add. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology ENNReal
namespace XXZ.Step70.Angles

abbrev Cylinder := ℝ × AddCircle (2*π)

namespace Pair

def phase (p : Pair) (α : ℝ) :=
  if p.b α < p.a α then π*(1-p.m) else π*(1-p.n)

theorem phase_left (p : Pair) {α : ℝ} (h : p.b α < p.a α) :
    p.phase α + p.rowLength α * (π*α) = π - π * p.a α := by
  simp only [phase,rowLength,ite_eq_left h]
  rw [a]
  ring

theorem phase_right (p : Pair) {α : ℝ} (h : p.a α < p.b α) :
    p.phase α + p.rowLength α * (π*α) = π + π * p.b α := by
  simp only [phase,rowLength,ite_eq_right (not_lt.mpr h.le)]
  rw [b]
  ring

/-- The member index starts at zero. -/
def angle (p : Pair) (α : ℝ) (i : ℕ) : AddCircle (2*π) :=
  ((p.phase α + (2*(i:ℝ)+1-p.rowLength α)*(π*α) : ℝ) : AddCircle (2*π))

def rowMeasure (p : Pair) (α : ℝ) : Measure Cylinder :=
  Measure.sum fun i : Fin (p.rowLength α) =>
    Measure.map (fun x : ℝ => (x,p.angle α i))
      (volume.withDensity (fun x => ENNReal.ofReal (p.rowDensity α x)))

theorem rowMeasure_univ (p : Pair) {α : ℝ} (hα : p.Active α) :
    p.rowMeasure α univ =
      ENNReal.ofReal ((p.rowLength α:ℝ) * (∫ x, p.rowDensity α x)) := by
  obtain ⟨hi,hp,_⟩ := p.row_data hα
  have he (i : Fin (p.rowLength α)) :
      Measure.map (fun x : ℝ => (x,p.angle α i))
        (volume.withDensity (fun x => ENNReal.ofReal (p.rowDensity α x))) univ =
          ENNReal.ofReal (∫ x, p.rowDensity α x) := by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hp)]
  rw [rowMeasure,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

end Pair

def candidate (α : ℝ) : Measure Cylinder :=
  Measure.sum fun n => (state α n).rowMeasure α

def candidateTail (α : ℝ) (n : ℕ) : Measure Cylinder :=
  Measure.sum fun k => (state α (k+n)).rowMeasure α

def memberAngles (α : ℝ) : Set (AddCircle (2*π)) :=
  Set.range fun z : ℕ × ℕ => (state α z.1).angle α z.2

theorem memberAngles_countable (α : ℝ) : (memberAngles α).Countable := countable_range _

variable {α : ℝ}

theorem candidate_univ (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) : candidate α univ = 2 := by
  have hs := mass_total hα hi
  rw [candidate,Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [Pair.rowMeasure_univ _ (state_active hα _)]
  change (∑' i, ENNReal.ofReal (rowMass α i)) = 2
  rw [← ENNReal.ofReal_tsum_of_nonneg (rowMass_nonneg hα) hs.summable,hs.tsum_eq]
  norm_num

theorem candidate_finite (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) :
    IsFiniteMeasure (candidate α) := ⟨by rw [candidate_univ hα hi]; norm_num⟩

theorem candidateTail_univ (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (n : ℕ) :
    candidateTail α n univ = ENNReal.ofReal ((state α n).remainder) := by
  have hs := mass_tail hα hi n
  rw [candidateTail,Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [Pair.rowMeasure_univ _ (state_active hα _)]
  change (∑' k, ENNReal.ofReal (rowMass α (k+n))) = _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => rowMass_nonneg hα (k+n)) hs.summable,hs.tsum_eq]
  rfl

theorem candidate_concentrated (α : ℝ) :
    candidate α (Prod.snd ⁻¹' memberAngles α)ᶜ = 0 := by
  have hm : MeasurableSet (Prod.snd ⁻¹' memberAngles α : Set Cylinder)ᶜ :=
    ((memberAngles_countable α).measurableSet.preimage measurable_snd).compl
  rw [candidate,Measure.sum_apply _ hm,tsum_eq_zero_iff]
  intro n
  rw [Pair.rowMeasure,Measure.sum_apply _ hm,tsum_eq_zero_iff]
  intro i
  rw [Measure.map_apply (by fun_prop) hm]
  have he : (fun x : ℝ => (x,(state α n).angle α i)) ⁻¹' (Prod.snd ⁻¹' memberAngles α)ᶜ = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    exact hx ⟨(n,i),rfl⟩
  rw [he,measure_empty]

end XXZ.Step70.Angles
