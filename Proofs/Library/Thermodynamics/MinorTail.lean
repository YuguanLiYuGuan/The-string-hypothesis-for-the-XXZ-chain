import XXZ.PhaseFourMinorErrorCost
import Mathlib.Data.Finset.Powerset

/-! A cutoff depending on the current list of sizes realizes the exact
largest-d sum. This also covers d=0 and d exceeding the list length. -/
noncomputable section
open Real Finset
namespace XXZ.Step70.Volume
variable {m : Type} [Fintype m]

def excess (x t : ℝ) := max (x-t) 0

theorem cutoff (d : ℕ) (f : m → ℝ) (h : ∀ i, 0 ≤ f i) :
    ∃ (t : ℝ) (D : Finset m), 0 ≤ t ∧ D.card ≤ d ∧
      (∑ i, excess (f i) t) + d*t = ∑ i ∈ D, f i := by
  classical
  by_cases hd : d < Fintype.card m
  · have he : (univ.powersetCard d : Finset (Finset m)).Nonempty :=
      powersetCard_nonempty.mpr (by simpa using hd.le)
    obtain ⟨D,hD,hmax⟩ := exists_max_image _ (fun s => ∑ i ∈ s, f i) he
    have heq := (mem_powersetCard.mp hD).2
    have hu : D ⊂ univ := ssubset_iff_of_subset (subset_univ _) |>.mpr (by
      by_contra hn
      push Not at hn
      have hm : D = univ := eq_univ_of_forall (fun i => hn i (mem_univ i))
      rw [hm,card_univ] at heq; omega)
    obtain ⟨j,hj,hj'⟩ := exists_max_image (univ \ D) f (sdiff_nonempty.mpr
      (not_subset.mpr ((ssubset_iff_of_subset (subset_univ _)).mp hu)))
    have hjD := (mem_sdiff.mp hj).2
    have hlow (i) (hi : i ∈ D) : f j ≤ f i := by
      have hn : j ∉ D.erase i := fun hj => hjD (mem_of_mem_erase hj)
      have ht : insert j (D.erase i) ∈ univ.powersetCard d := by
        apply mem_powersetCard.mpr
        refine ⟨subset_univ _,?_⟩
        rw [card_insert_of_notMem hn,card_erase_add_one hi,heq]
      have hx := hmax _ ht
      rw [sum_insert hn] at hx
      exact le_of_add_le_add_right (hx.trans_eq (add_sum_erase D f hi).symm)
    refine ⟨f j,D,h j,heq.le,?_⟩
    have he₁ : (∑ i, excess (f i) (f j)) = ∑ i ∈ D, (f i - f j) := by
      rw [← sum_subset (s₁:=D) (s₂:=univ) (f:=fun i => excess (f i) (f j))
        (subset_univ _) (by
          intro i hi hn
          exact max_eq_right (sub_nonpos.mpr (hj' i (mem_sdiff.mpr ⟨hi,hn⟩))))]
      exact sum_congr rfl fun i hi => max_eq_left (sub_nonneg.mpr (hlow i hi))
    rw [he₁,sum_sub_distrib,sum_const,nsmul_eq_mul,heq,sub_add_cancel]
  refine ⟨0,univ,le_rfl,by simpa using (not_lt.mp hd),?_⟩
  simp [excess,h]

end XXZ.Step70.Volume
end

