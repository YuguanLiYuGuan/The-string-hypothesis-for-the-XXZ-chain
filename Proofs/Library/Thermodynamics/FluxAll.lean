import XXZ.PhaseFourFluxShort
import XXZ.PhaseFourSiteJacDiagonal

/-! Actual numbering of the two deletions for each site. -/
noncomputable section
open Finset Real
namespace XXZ.Step70.Volume
open Step68.Shift Angles
variable {n q b p a : ℕ} {w : Window n q b p a}
namespace Window

open Smooth
variable {l M K : ℝ}


namespace Arrangement
variable {ι : Type} [Fintype ι] {d : ι → ℕ} {A : w.Arrangement d}

theorem Shifted.lower (s : A.Shifted K)
    {x : Mark d} {e : Bool} {k : Fin q} (hk : k ≠ A.member x)
    (h : ¬adjacent x e (A.member.symm k)) :
    K⁻¹ ≤ ‖w.root k-z w.η (w.v (A.member x)) e‖ := by
  have hx : x ≠ A.member.symm k := fun he =>
    hk (by rw [he,Equiv.apply_symm_apply])
  rw [norm_sub_rev]
  simpa only [Equiv.apply_symm_apply] using s.selected x e _ hx h

set_option maxHeartbeats 640000 in
theorem Shifted.short (s : A.Shifted K) (r : w.Strip l M K)
    (hγ : ∀ j, w.γ j ≠ 0)
    (hs : ∀ j, 1/4 ≤ ‖sincH (w.γ j)‖ ∧ ‖sincH (w.γ j)‖ ≤ 1)
    (i : Fin q) (e : Bool) : w.Short i e K l M := by
  obtain ⟨i,rfl⟩ := A.member.surjective i
  cases e
  · obtain ⟨g|j,rfl⟩ := (later A.positive).surjective i
    · change w.Short (A.member g.val) false K l M
      apply short_adj r (A.member.injective.ne (prev_ne g)) _ _ (hγ (A.edge g))
        (hs (A.edge g))
      · intro u hu h'
        exact s.lower hu fun hm => h' (by rw [←right_only hm,Equiv.apply_symm_apply])
      · have hh : w.order (.inl (.inr (A.edge g)))=(A.member g.val,false) := A.right g
        simp [cost,←hh]
      · right
        rw [A.gap,fullArg]
        simp only [Bool.false_eq_true,ite_false]
        ring
    · change w.Short (A.member (front A.positive j)) false K l M
      obtain ⟨b',_,he⟩ := A.first j
      exact short_end r (w.cost_endpoint b' he)
        (fun u hu => s.lower hu (no_first A.positive))
  obtain ⟨g|j,rfl⟩ := (earlier A.positive).surjective i
  · change w.Short (A.member (prev g)) true K l M
    apply short_adj r (A.member.injective.ne (prev_ne g).symm) _ _ (hγ (A.edge g))
      (hs (A.edge g))
    · intro u hu h'
      exact s.lower hu fun hm => h' (by rw [←left_only hm,Equiv.apply_symm_apply])
    · have hh : w.order (.inl (.inl (A.edge g)))=(A.member (prev g),true) := A.left g
      simp [cost,←hh]
    · left
      exact A.gap g
  change w.Short (A.member (back A.positive j)) true K l M
  obtain ⟨b',_,he⟩ := A.last j
  exact short_end r (w.cost_endpoint b' he) (fun u hu => s.lower hu (no_last A.positive))

end Arrangement

end Window
end XXZ.Step70.Volume
end

