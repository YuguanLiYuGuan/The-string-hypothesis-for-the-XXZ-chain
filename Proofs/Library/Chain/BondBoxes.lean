import Batch
import Moments

/-! Product of the free-end bond measures. We first prove equality on
measurable rectangles. This avoids a measurable choice of a sorting
permutation. Uses Measure.pi_eq and map_comap_subtype_coe. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace XXZ.AnnalsGibbs.Original.Batch

variable {L n : ℕ}

def packOne (σ : Fin n → Bool) (t : Fin n → ℝ) : Record :=
  if ht : t ∈ simplex σ then fromTimes σ ⟨t,ht⟩ else empty

theorem packOne_measurable (σ : Fin n → Bool) : Measurable (packOne σ) :=
  (measurable_times σ).dite (g := fun _ => empty) measurable_const (measurable_simplex σ)

def part (σ : Fin n → Bool) : Measure Record :=
  (volume.restrict (simplex σ)).map (packOne σ)

theorem part_eq (σ : Fin n → Bool) :
    part σ = (volume.comap (Subtype.val : simplex σ → Fin n → ℝ)).map (fromTimes σ) := by
  rw [part, ← map_comap_subtype_coe (measurable_simplex σ),
    Measure.map_map (packOne_measurable σ) measurable_subtype_coe]
  congr 1
  funext t
  simp [packOne,t.property]

theorem part_zero (σ : Fin 0 → Bool) : part σ = Measure.dirac empty := by
  have he : simplex σ = univ := by
    ext t
    simp [simplex,total,StrictMono]
  rw [part,he,Measure.restrict_univ, volume_pi, Measure.pi_of_empty,
    Measure.map_dirac' (packOne_measurable σ)]
  congr 1
  simp [packOne, fromTimes,empty,he]

theorem path_apply (A : Set Record) (ha : MeasurableSet A) :
    pathMeasure A = ∑' n, ∑' σ : Fin n → Bool, part σ A := by
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp only [pathMeasure,add_apply,Measure.sum_apply _ ha,part_zero]
  have h0 : (∑' _ : Fin 0 → Bool, Measure.dirac empty A) = Measure.dirac empty A := by
    rw [tsum_fintype,Fintype.sum_unique]
  rw [h0]
  simp only [part_eq]

theorem distribute {α : Fin L → Type} (f : ∀ i, α i → ℝ≥0∞) :
    (∏ i, ∑' j, f i j) = ∑' v : ∀ i, α i, ∏ i, f i (v i) := by
  induction L with
  | zero =>
    let _ : Unique (∀ i, α i) := Pi.uniqueOfIsEmpty _
    rw [tsum_fintype, Fintype.sum_unique]
    simp
  | succ L ih =>
    rw [← (Fin.consEquiv α).tsum_eq,tsum_prod',Fin.prod_univ_succ]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ih (α := fun i => α i.succ) (fun i => f i.succ),← ENNReal.tsum_mul_right]
    exact tsum_congr fun _ => ENNReal.tsum_mul_left.symm

variable {ℓ : Fin L → ℕ}

def unc (ℓ : Fin L → ℕ) (t : ∀ i, Fin (ℓ i) → ℝ) : Slot ℓ → ℝ :=
  fun j => t j.1 j.2

theorem unc_meas (ℓ : Fin L → ℕ) : Measurable (unc ℓ) :=
  Measurable.of_eval fun j => (measurable_pi_apply j.2).comp (measurable_pi_apply j.1)

theorem unc_vol (ℓ : Fin L → ℕ) :
    (volume : Measure (Slot ℓ → ℝ)) = volume.map (unc ℓ) := by
  rw [volume_pi]
  apply Measure.pi_eq
  intro A ha
  rw [Measure.map_apply (unc_meas _) (MeasurableSet.pi countable_univ fun j _ => ha j)]
  have h : unc ℓ ⁻¹' (univ.pi A) =
      univ.pi (fun i => univ.pi (fun j => A ⟨i,j⟩)) := by
    ext t
    simp [unc, Set.mem_pi, Sigma.forall]
  rw [h, volume_pi_pi,Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun i _ => volume_pi_pi _

def times (i : Fin L) (u : Slot ℓ → ℝ) : Fin (ℓ i) → ℝ :=
  fun j => u ⟨i,j⟩

def loc (σ : Slot ℓ → Bool) (i : Fin L) (j : Fin (ℓ i)) : Bool := σ ⟨i,j⟩

def box (σ : Slot ℓ → Bool) : Set (Slot ℓ → ℝ) :=
  {u | ∀ i, times i u ∈ simplex (loc σ i)}

def pack (σ : Slot ℓ → Bool) (u : Slot ℓ → ℝ) : Fin L → Record :=
  fun i => packOne (loc σ i) (times i u)

theorem times_meas (i : Fin L) : Measurable (times (ℓ := ℓ) i) :=
  Measurable.of_eval fun j => measurable_pi_apply (⟨i,j⟩ : Slot ℓ)

theorem box_meas (σ : Slot ℓ → Bool) : MeasurableSet (box σ) := by
  simp only [box,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => times_meas i (measurable_simplex _)

theorem pack_meas (σ : Slot ℓ → Bool) : Measurable (pack σ) :=
  Measurable.of_eval fun i => (packOne_measurable _).comp (times_meas i)

def chart (σ : Slot ℓ → Bool) : Measure (Fin L → Record) :=
  (volume.restrict (box σ)).map (pack σ)

theorem chart_apply (σ : Slot ℓ → Bool) (A : Fin L → Set Record)
    (hA : ∀ i, MeasurableSet (A i)) :
    chart σ (univ.pi A) = ∏ i, part (loc σ i) (A i) := by
  have hm := MeasurableSet.pi countable_univ (fun i _ => hA i)
  have ht := (pack_meas σ) hm
  rw [chart, Measure.map_apply (pack_meas σ) hm, Measure.restrict_apply ht,
      unc_vol ℓ, Measure.map_apply (unc_meas ℓ) (ht.inter (box_meas σ))]
  have he : unc ℓ ⁻¹' (pack σ ⁻¹' univ.pi A ∩ box σ) =
      univ.pi fun i => packOne (loc σ i) ⁻¹' A i ∩ simplex (loc σ i) := by
    ext t
    simp [Set.mem_pi, pack,box,forall_and]
    rfl
  rw [he,volume_pi_pi]
  exact Finset.prod_congr rfl fun i _ => by
    rw [part,Measure.map_apply (packOne_measurable _) (hA i),
      Measure.restrict_apply (packOne_measurable _ (hA i))]

theorem chart_sum (L : ℕ) :
    Measure.pi (fun _ : Fin L => pathMeasure) =
      Measure.sum (fun ℓ : Fin L → ℕ => Measure.sum (fun σ : Slot ℓ → Bool => chart σ)) := by
  apply Measure.pi_eq
  intro A ha
  have hm := MeasurableSet.pi countable_univ (fun i _ => ha i)
  simp only [Measure.sum_apply _ hm,chart_apply _ _ ha, path_apply _ (ha _)]
  rw [distribute (α := fun _ => ℕ)]
  refine tsum_congr fun ℓ => ?_
  rw [distribute (α := fun i => Fin (ℓ i) → Bool)]
  exact (Equiv.piCurry (fun i (_ : Fin (ℓ i)) => Bool)).tsum_eq
    (fun v => ∏ i, part (v i) (A i))

end XXZ.AnnalsGibbs.Original.Batch
