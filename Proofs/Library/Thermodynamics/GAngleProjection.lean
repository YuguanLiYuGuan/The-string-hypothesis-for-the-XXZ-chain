import XXZ.PhaseFourGAngleCylinder
import XXZ.PhaseFourGAngleTerminal

/-! Step 70 §5.1. A finite initial segment and the two terminal rational rows. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal
namespace XXZ.Step70.Angles

theorem candidate_real_univ {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) :
    (candidate α).map Prod.fst univ = 2 := by
  rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,candidate_univ hα hi]

def prefixMeasure (α : ℝ) (n : ℕ) : Measure Cylinder :=
  ∑ k ∈ Finset.range n, (state α k).rowMeasure α

variable {α : ℝ} {s r : ℕ}

theorem prefixMeasure_univ (hα : α ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    prefixMeasure α n univ = ENNReal.ofReal (2 - (state α n).remainder) := by
  rw [prefixMeasure,_root_.sum_apply,← mass_used hα,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => rowMass_nonneg hα i)]
  exact Finset.sum_congr rfl fun i _ => (state α i).rowMeasure_univ (state_active hα i)

theorem prefixMeasure_le (α : ℝ) (n : ℕ) : prefixMeasure α n ≤ candidate α := by
  refine Measure.le_iff.mpr fun E hE => ?_
  rw [prefixMeasure,_root_.sum_apply,candidate,Measure.sum_apply _ hE]
  exact sum_le_tsum _

theorem prefixMeasure_mono (α : ℝ) : Monotone (prefixMeasure α) := by
  intro n m h
  refine Measure.le_iff.mpr fun E hE => ?_
  rw [prefixMeasure,prefixMeasure,_root_.sum_apply,_root_.sum_apply]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

def terminalRowMeasure (u v s : ℕ) (α φ : ℝ) : Measure Cylinder :=
  Measure.sum fun i : Fin u =>
    Measure.map (fun x : ℝ => (x,((φ + (2*(i:ℝ)+1-u)*(π*α) : ℝ) : AddCircle (2*π))))
      (volume.withDensity (fun x => ENNReal.ofReal (terminalDensity u v s x)))

theorem terminalRowMeasure_univ {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hs : 1 < s)
    (α φ : ℝ) :
    terminalRowMeasure u v s α φ univ =
      ENNReal.ofReal ((u:ℝ) * (∫ x, terminalDensity u v s x)) := by
  obtain ⟨hi,hp,_⟩ := terminalDensity_data hu hv hs
  have he (i : Fin u) :
      Measure.map (fun x : ℝ => (x,((φ + (2*(i:ℝ)+1-u)*(π*α) : ℝ) : AddCircle (2*π))))
        (volume.withDensity (fun x => ENNReal.ofReal (terminalDensity u v s x))) univ =
          ENNReal.ofReal (∫ x, terminalDensity u v s x) := by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => (hp x).le)]
  rw [terminalRowMeasure,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

def rationalCandidate (α : ℝ) (s : ℕ) : Measure Cylinder :=
  let p := state α s
  prefixMeasure α s + (terminalRowMeasure p.u p.v s α (π*(1-p.m)) +
    terminalRowMeasure p.v p.u s α (π*(1-p.n)))

theorem prefix_le_rationalCandidate (α : ℝ) {n : ℕ} (h : n ≤ s) :
    prefixMeasure α n ≤ rationalCandidate α s := by
  exact (prefixMeasure_mono α h).trans (Measure.le_add_right le_rfl)

theorem rationalCandidate_univ (hα : α ∈ Ioo (0:ℝ) 1) (hs : 0 < s) (he : α*s = r)
    (hr : Nat.Coprime r s) :
    rationalCandidate α s univ = ENNReal.ofReal (2 - 2/(s:ℝ)) := by
  have hu := (state α s).hu
  have hv := (state α s).hv
  have hs' : 1 < s := by have := rational_lengths hα hs he hr; omega
  have h1 := terminalDensity_data hu hv hs'
  have h2 := terminalDensity_data hv hu hs'
  have hn1 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (state α s).u) (integral_nonneg (μ := volume) fun x => (h1.2.1 x).le)
  have hn2 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (state α s).v) (integral_nonneg (μ := volume) fun x => (h2.2.1 x).le)
  rw [rationalCandidate,add_apply,add_apply,prefixMeasure_univ hα,
    terminalRowMeasure_univ hu hv hs',terminalRowMeasure_univ hv hu hs',
    ← rational_mass_total hα hs he hr,← mass_used hα,terminalMass,
    ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => rowMass_nonneg hα i) (add_nonneg hn1 hn2),
    ENNReal.ofReal_add hn1 hn2]

end XXZ.Step70.Angles
