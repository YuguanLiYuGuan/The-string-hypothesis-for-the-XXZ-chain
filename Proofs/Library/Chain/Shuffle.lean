import NoTies
import Mathlib.Data.Fin.Tuple.Sort

/-! Ordered event times for a fixed list of bond labels. The volume of
the product of local order regions splits without a factorial. We use
Tuple.monotone_sort, volume_measurePreserving_piCongrLeft and
MeasurePreserving.setLIntegral_comp_preimage_emb from Mathlib 4.36. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace XXZ.AnnalsGibbs.Original
namespace EventTimes

variable {n : ℕ}
abbrev Times (k : ℕ) := Fin k → ℝ

def reorder (e : Equiv.Perm (Fin n)) : Times n ≃ᵐ Times n :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e.symm

theorem reindex (e : Equiv.Perm (Fin n)) (t : Times n) :
    reorder e t = t ∘ e := by
  funext i
  unfold reorder
  rw [MeasurableEquiv.coe_piCongrLeft]
  exact (show (Equiv.piCongrLeft (fun _ : Fin n => ℝ) e.symm) t i = t (e i) by
    simpa using Equiv.piCongrLeft_apply_apply (fun _ : Fin n => ℝ) e.symm t (e i))

theorem preserving (e : Equiv.Perm (Fin n)) :
    MeasurePreserving (reorder e) volume volume := volume_measurePreserving_piCongrLeft _ _

theorem ae_distinct (k : ℕ) : ∀ᵐ t : Times k, Function.Injective t := by
  have hd : ∀ᵐ p ∂(volume.prod volume : Measure (ℝ × ℝ)), p.1 ≠ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    exact .of_forall fun x => by simp [ae_iff]
  have h : ∀ᵐ t : Times k, ∀ i j, i ≠ j → t i ≠ t j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases he : i = j
    · exact .of_forall fun _ hij => (hij he).elim
    · exact ((pi_pair_projection volume i j he).ae hd).mono fun _ h _ => h
  exact h.mono fun _ ht _ _ he => by_contra fun hn => ht _ _ hn he

def chamber (e : Equiv.Perm (Fin n)) : Set (Times n) := {t | StrictMono (t ∘ e)}

theorem measurable_chamber (e : Equiv.Perm (Fin n)) : MeasurableSet (chamber e) := by
  simp only [chamber,StrictMono, Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  exact MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_pi_apply (e i)) (measurable_pi_apply (e j))

theorem disjoint_chambers (k : ℕ) :
    Pairwise (Function.onFun Disjoint (chamber (n := k))) := by
  intro e f hef
  apply disjoint_left.mpr
  intro t he hf
  have hm : StrictMono (t ∘ e) := he
  have hn : StrictMono (t ∘ f) := hf
  have H := hm.eq_of_range_eq hn (by rw [e.surjective.range_comp, f.surjective.range_comp])
  have hi : Function.Injective t := by
    intro x y hxy
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,rfl⟩ := e.surjective y
    exact congrArg e (hm.injective hxy)
  exact hef (Equiv.ext fun i => hi (congrFun H i))

theorem chamber_cover (s : Set (Times n)) :
    s =ᵐ[volume] ⋃ e : Equiv.Perm (Fin n), s ∩ chamber e := by
  filter_upwards [ae_distinct n] with t ht
  constructor
  · intro h
    exact mem_iUnion.mpr ⟨Tuple.sort t,h,
      (Tuple.monotone_sort t).strictMono_of_injective (ht.comp (Tuple.sort t).injective)⟩
  · intro h
    obtain ⟨_,hs,_⟩ := mem_iUnion.mp h
    exact hs

def ordered (R : Fin n → Fin n → Prop) : Set (Times n) :=
  {t | (∀ i, t i ∈ Ioo 0 1) ∧ ∀ i j, R i j → t i < t j}

def preserves (R : Fin n → Fin n → Prop) (e : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, R i j → e.symm i < e.symm j

theorem measurable_ordered (R : Fin n → Fin n → Prop) : MeasurableSet (ordered R) := by
  simp only [ordered, Set.ofPred_and, Set.ofPred_forall]
  refine (MeasurableSet.iInter (fun i => measurable_pi_apply i measurableSet_Ioo)).inter ?_
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

theorem reindex_order (R : Fin n → Fin n → Prop) (e : Equiv.Perm (Fin n)) :
    reorder e.symm ⁻¹' (ordered R ∩ chamber e) =
      if preserves R e then ordered (· < ·) else ∅ := by
  ext t
  have h0 : (t ∘ e.symm) ∘ e = t := by ext i; simp
  have h1 : (∀ i, (t ∘ e.symm) i ∈ Ioo 0 1) ↔ ∀ i, t i ∈ Ioo 0 1 :=
    ⟨fun h i => by simpa using h (e i),fun h i => h (e.symm i)⟩
  rw [mem_preimage,reindex,mem_inter_iff]
  change _ ∧ StrictMono ((t ∘ e.symm) ∘ e) ↔ _
  rw [h0]
  split
  · rename_i h
    exact ⟨fun h => ⟨h1.mp h.1.1,h.2⟩,
      fun ht => ⟨⟨h1.mpr ht.1,fun i j hij => ht.2 _ _ (h i j hij)⟩,ht.2⟩⟩
  · rename_i h
    exact ⟨fun ht => (h fun i j hij => ht.2.lt_iff_lt.mp (ht.1.2 i j hij)).elim,
      fun ht => ht.elim⟩

theorem shuffle (R : Fin n → Fin n → Prop) (F : Times n → ℝ≥0∞) :
    (∫⁻ t in ordered R, F t) = ∑ e : Equiv.Perm (Fin n),
      if preserves R e then ∫⁻ t in ordered (· < ·), F (t ∘ e.symm) else 0 := by
  rw [Measure.restrict_congr_set (chamber_cover (ordered R)),
    lintegral_iUnion (fun e => (measurable_ordered R).inter (measurable_chamber e))
      (fun i j h => (disjoint_chambers n h).mono inter_subset_right inter_subset_right),
    tsum_fintype]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← (preserving e.symm).setLIntegral_comp_preimage_emb
    (reorder e.symm).measurableEmbedding, reindex_order]
  split <;> simp [reindex]

end EventTimes
end XXZ.AnnalsGibbs.Original
