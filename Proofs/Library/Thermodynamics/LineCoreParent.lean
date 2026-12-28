import XXZ.PhaseFourLineCoreChild
/-! Step 70 §6. Uniform separation of the limiting logarithmic heights. -/
noncomputable section
open Real Filter Set 
open scoped Topology
namespace XXZ.Step70.Angular
open Fusion
set_option maxHeartbeats 650000
variable {z H l r : ℤ → ℝ} {a x : ℝ} {p i k b j q : ℤ}

def Nearest (z : ℤ → ℝ) (k b : ℤ) :=
  ∀ w ∈ uIcc b k, w ≠ k → z k < z w

lemma enclose (hi : Function.Injective z) (hp : p < k) (hq : k < q)
    (h₁ : z p < z k) (h₂ : z q < z k) (hb : Nearest z k b) :
    ∃ i j, p ≤ i ∧ j ≤ q ∧ Allowed z i j ∧ Pivot z i k j ∧ i < b ∧ b < j := by
  classical
  let A := (Finset.Ico p k).filter (fun i => z i < z k)
  let B := (Finset.Ioc k q).filter (fun j => z j < z k)
  have ha : A.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl,hp⟩,h₁⟩⟩
  have hc : B.Nonempty := ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq,le_rfl⟩,h₂⟩⟩
  let i := A.max' ha
  let j := B.min' hc
  obtain ⟨hia,hle⟩ := Finset.mem_filter.mp (A.max'_mem ha)
  obtain ⟨hjb,hge⟩ := Finset.mem_filter.mp (B.min'_mem hc)
  obtain ⟨hil,hir⟩ := Finset.mem_Ico.mp hia
  obtain ⟨hjl,hjr⟩ := Finset.mem_Ioc.mp hjb
  have he : Pivot z i k j := by
    refine ⟨hir,hjl,fun w hw hw' hk => lt_of_le_of_ne ?_ (hi.ne hk.symm)⟩
    apply le_of_not_gt
    intro ht
    rcases lt_or_gt_of_ne hk with h|h
    · exact hw.not_ge (Finset.le_max' A w (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨hil.trans hw.le,h⟩,ht⟩))
    exact hw'.not_ge (Finset.min'_le B w (Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨h,hw'.le.trans hjr⟩,ht⟩))
  refine ⟨i,j,hil,hjr,⟨hir.trans hjl,?_⟩,he,?_,?_⟩
  · intro w hw hw'
    have h : z k ≤ z w := by
      by_cases h : w=k
      · rw [h]
      exact (he.2.2 w hw hw' h).le
    exact ⟨hle.trans_le h,hge.trans_le h⟩
  · by_contra! ht
    exact hle.not_ge (hb i (mem_uIcc.mpr (.inl ⟨ht,hir.le⟩)) hir.ne).le
  by_contra! ht
  exact hge.not_ge (hb j (mem_uIcc.mpr (.inr ⟨hjl.le,ht⟩)) hjl.ne').le

lemma long_step (hi : Function.Injective z) (hf : Fits z H l r) (hg : FourGaps a z H)
    (ht : Ranked z H) {d : ℝ} (hm : Margin a p q d) (hp : p < k) (hq : k < q)
    (h₁ : z p < z k) (h₂ : z q < z k) (hb : Nearest z k b) :
    d * (H k-H b) ≤ total H l r k - total H l r b := by
  obtain ⟨i,j,hp',hq',ha,hk,hb,hb'⟩ := enclose hi hp hq h₁ h₂ hb
  exact compare_inside hi hf hg ht hm hp' hq' ha hk hb hb'


end XXZ.Step70.Angular
end

