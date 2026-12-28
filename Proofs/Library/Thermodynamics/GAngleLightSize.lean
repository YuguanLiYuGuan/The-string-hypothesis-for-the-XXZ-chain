import XXZ.PhaseFourGAngleLightCover

/-! Step 70, step70_assignment.md §3. Cardinalities and radius
sums after including all required lifts. Write L for (log n)^4
and S for the bound on the sum of radii per unit constant. -/
noncomputable section
open Metric Set
open scoped Classical
namespace XXZ.Step70.Angles.Assignment.Discs.Family

variable {p : ℝ} {ι : Type*} {F : Family p ι} {K : Set ℂ}
  {D L n S : ℝ}

structure Sizes (F : Family p ι) (D L n S : ℝ) : Prop where
  shifts : (F.shifts.card:ℝ) ≤ D
  small : (F.small.card:ℝ) ≤ D*n
  extra : (F.extra.card:ℝ) ≤ D*n
  large : (F.large.card:ℝ) ≤ D*L
  total : (∑ d ∈ F.large, d.2) ≤ D*S
  pad : F.pad = 2/n^2

def bigCoeff (D : ℝ) : ℝ := 2*D^2
def smallCoeff (D : ℝ) : ℝ := 2*(D^2+D)

variable (hs : F.Sizes D L n S)
include hs

theorem Sizes.nonneg : 0 ≤ D := (Nat.cast_nonneg _).trans hs.shifts

theorem Sizes.large_card :
    (F.shifts.card:ℝ)*F.large.card ≤ D^2*L := by
  exact (mul_le_mul hs.shifts hs.large (Nat.cast_nonneg _) hs.nonneg).trans_eq (by ring)

theorem Sizes.big_card : (F.big.card:ℝ) ≤ bigCoeff D*L := by
  rw [Family.big_card,Nat.cast_mul,bigCoeff]
  exact hs.large_card.trans (by linarith [show (0:ℝ) ≤ F.shifts.card*F.large.card by positivity,
    hs.large_card])

theorem Sizes.small_count :
    (F.shifts.card:ℝ)*F.small.card+F.extra.card ≤ (D^2+D)*n := by
  have h := mul_le_mul hs.shifts hs.small (Nat.cast_nonneg _) hs.nonneg
  exact (add_le_add h hs.extra).trans_eq (by ring)

theorem Sizes.small_sum (he : 0 ≤ F.eta) :
    ((F.shifts.card:ℝ)*F.small.card+F.extra.card)*(2*F.eta) ≤ smallCoeff D*n*F.eta := by
  exact (mul_le_mul_of_nonneg_right hs.small_count (mul_nonneg zero_le_two he)).trans_eq
    (by unfold smallCoeff; ring)

theorem Sizes.ordinary_sum (he : 0 ≤ F.eta) (h : ¬ F.Exceptional K) :
    (∑ i ∈ labels F.indices F.pos K, F.radius i) ≤ smallCoeff D*n*F.eta :=
  (F.ordinary_sum he h).trans (hs.small_sum he)

theorem Sizes.large_sum (hv : F.Valid) :
    (F.shifts.card:ℝ)*(10*(∑ d ∈ F.large, d.2)+F.large.card*F.pad) ≤
      5*(bigCoeff D*S)+2*(bigCoeff D*L)/n^2 := by
  have h₀ : 0 ≤ ∑ d ∈ F.large, d.2 := Finset.sum_nonneg fun d hd => (hv.range d hd).1
  have h₁ := mul_le_mul hs.shifts hs.total h₀ hs.nonneg
  have h₂ := mul_le_mul_of_nonneg_right hs.big_card hv.padded.le
  rw [Family.big_card,Nat.cast_mul,hs.pad] at h₂
  calc
    _ = 10*((F.shifts.card:ℝ)*(∑ d ∈ F.large, d.2)) +
        (F.shifts.card*F.large.card:ℝ)*(2/n^2) := by rw [hs.pad]; ring
    _ ≤ 10*(D*(D*S)) + (bigCoeff D*L)*(2/n^2) :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₂
    _ = _ := by unfold bigCoeff;ring

theorem Sizes.radius_sum (hv : F.Valid) :
    (∑ i ∈ F.indices, F.radius i) ≤
      5*(bigCoeff D*S)+2*(bigCoeff D*L)/n^2+smallCoeff D*n*F.eta := by
  rw [Family.radius_sum]
  exact add_le_add (hs.large_sum hv) (hs.small_sum hv.positive.le)

theorem Sizes.component_sum (hv : F.Valid) (K : Set ℂ) :
    (∑ i ∈ labels F.indices F.pos K, F.radius i) ≤
      5*(bigCoeff D*S)+2*(bigCoeff D*L)/n^2+smallCoeff D*n*F.eta :=
  (Finset.sum_le_sum_of_subset_of_nonneg labels_subset
    (fun i hi _ => hv.radius_nonneg i hi)).trans (hs.radius_sum hv)

theorem Sizes.disjoint_sum (hv : F.Valid) {U : Finset (Set ℂ)} (hU : U ⊆ F.pieces) :
    (∑ K ∈ U, ∑ i ∈ labels F.indices F.pos K, F.radius i) ≤
      5*(bigCoeff D*S)+2*(bigCoeff D*L)/n^2+smallCoeff D*n*F.eta := by
  rw [←Finset.sum_biUnion (pairwise_labels U hU)]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun i hi _ => hv.radius_nonneg i hi)) (hs.radius_sum hv)
  intro i hi
  obtain ⟨_,_,hj⟩ := Finset.mem_biUnion.mp hi
  exact labels_subset hj

theorem Sizes.exceptional_card {U : Finset (Set ℂ)} (hU : U ⊆ F.pieces)
    (he : ∀ K ∈ U, F.Exceptional K) :
    (U.card:ℝ) ≤ bigCoeff D*L := by
  let a : Set ℂ → Finset (Label p ι) := fun V => labels F.indices F.pos V ∩ F.big
  have hp : (↑U : Set (Set ℂ)).PairwiseDisjoint a :=
    fun _ hi _ hj hne => Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
      (pairwise_labels U hU hi hj hne)
  have hc : U.card ≤ F.big.card := by
    calc
      U.card = ∑ _K ∈ U, 1 := by simp
      _ ≤ ∑ K ∈ U, (a K).card := by
        refine Finset.sum_le_sum fun K hK => ?_
        obtain ⟨i,hi,hg⟩ := he K hK
        exact Finset.card_pos.mpr ⟨i,Finset.mem_inter.mpr ⟨hi,hg⟩⟩
      _ = (U.biUnion a).card := (Finset.card_biUnion hp).symm
      _ ≤ F.big.card := by
        refine Finset.card_le_card fun i hi => ?_
        obtain ⟨_,_,hj⟩ := Finset.mem_biUnion.mp hi
        exact (Finset.mem_inter.mp hj).2
  exact (Nat.cast_le.mpr hc).trans hs.big_card

end XXZ.Step70.Angles.Assignment.Discs.Family
end
