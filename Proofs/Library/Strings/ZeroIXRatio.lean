import StringsIX.ZeroIXBasic

noncomputable section
namespace XXZ.StringsIX.FiniteDifference
open Finset Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 960000
variable {I : Type} [DecidableEq I] {i : I} {A B : Finset I}
  {F : Finset I → ℂ} {N : I → Finset I}

theorem single (F : Finset I → ℂ) (i : I) (B : Finset I) :
    diff F {i} B = F B - F (insert i B) := by
  rw [show ({i}:Finset I) = insert i ∅ from rfl,
    diff_insert _ (notMem_empty _),diff_empty,diff_empty]

theorem Control.iterate (hc : Control N F) (h : Disjoint A B) :
    ‖diff F A B‖ ≤ cost N A B * ‖F B‖ := by
  induction B using Finset.strongInductionOn generalizing A with
  | _ B ih =>
    by_cases hs : Disjoint (A.biUnion N) B
    · have hb : boundary N A B = ∅ := disjoint_iff_inter_eq_empty.mp hs
      rw [hc.factor h hs,norm_mul,cost,hb,card_empty,pow_zero,mul_one]
      exact mul_le_mul_of_nonneg_right (hc.small A) (norm_nonneg _)
    obtain ⟨i,hj,hi⟩ := not_disjoint_iff.mp hs
    have ha := disjoint_right.mp h hi
    have ht := erase_ssubset hi
    have hb := h.mono_right (erase_subset i B)
    have hi' : i ∉ B.erase i := notMem_erase i B
    have hu : Disjoint (insert i A) (B.erase i) :=
      disjoint_insert_left.mpr ⟨hi',hb⟩
    have h₀ := ih _ ht hb
    have h₁ := (ih _ ht hu).trans (mul_le_mul_of_nonneg_right
      (charge hc.degree ha) (norm_nonneg _))
    have h₂ := ih _ ht (disjoint_singleton_left.mpr hi')
    have h₃ : cost N {i} (B.erase i) ≤ 1/4 := by
      simpa [cost,boundary] using
        (charge (B:=B.erase i) hc.degree (notMem_empty i))
    rw [single,insert_erase hi] at h₂
    have h₄ : (3/4)*‖F (B.erase i)‖ ≤ ‖F B‖ := by
      linarith only [norm_sub_norm_le (F (B.erase i)) (F B),
        h₂.trans (mul_le_mul_of_nonneg_right h₃ (norm_nonneg _))]
    have h₅ : 0 ≤ cost N A (B.erase i) := by unfold cost; positivity
    rw [←insert_erase hi,diff_base ha,near i hi' hj,insert_erase hi]
    refine (norm_sub_le _ _).trans ?_
    linarith only [h₀,h₁, mul_le_mul_of_nonneg_left h₄ h₅,
      mul_nonneg h₅ (norm_nonneg (F (B.erase i)))]

theorem Control.ratio (hc : Control N F) (hi : i ∉ B) :
    ‖F B - F (insert i B)‖ ≤ 1/4 * ‖F B‖ := by
  have h := hc.iterate (disjoint_singleton_left.mpr hi)
  rw [single] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  simpa [cost,boundary] using (charge (B:=B) hc.degree (notMem_empty i))

theorem Control.nz (hc : Control N F) (B : Finset I) : F B ≠ 0 := by
  induction B using Finset.induction_on with
  | empty => rw [hc.unit]; exact one_ne_zero
  | @insert i B hi ih =>
    intro hh
    have h := hc.ratio hi
    rw [hh,sub_zero] at h
    linarith [norm_pos_iff.mpr ih]

#print axioms Control.nz
end XXZ.StringsIX.FiniteDifference
end
