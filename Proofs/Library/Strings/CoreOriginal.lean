import StringsIX.CoreRow
import StringsIX.CenterPiece

/-! A zero-order pass with both heights in the interior cannot visit
an endpoint. The proof keeps both indices of the physical matrix. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Inversion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm.Line
open Complex Filter Matrix Finset Product XXZ.StringsIX.Returns Reorder.Fusion
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {c : Model} {n m : ℕ}


theorem interior_enter (c : Model) (j : c.Core) : c.innerHeight (c.enter j) := by
  intro a he
  have hf := congrArg Fin.val he
  have := c.core_lt j
  cases a <;> simp [enter,terminal] at hf <;> omega

theorem enter_onto {i : c.Height} (h : c.innerHeight i) :
    ∃ j : c.Core, c.enter j = i := by
  have he := h false
  have hf := h true
  simp only [terminal,Bool.false_eq_true,ite_false,ite_true,Ne,Fin.ext_iff,
    Fin.val_zero,Fin.val_last] at he hf
  have hi := i.isLt
  refine ⟨⟨i.val-1,by omega⟩,?_⟩
  apply Fin.ext
  simp only [enter]
  omega

theorem sum_inside (f : c.Height → ℂ) (h : ∀ a, f (c.terminal a) = 0) :
    ∑ x, f x = ∑ j, f (c.enter j) := by
  have hi : Function.Injective c.enter := fun _ _ e => (c.enter_eq).mp e
  rw [← Finset.sum_image (f:=f) (g:=c.enter) (s:=Finset.univ) hi.injOn]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro x _ hx
  have h' : ¬ c.innerHeight x := fun he => hx (by
    obtain ⟨i,rfl⟩ := enter_onto he
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  unfold innerHeight at h'
  push Not at h'
  obtain ⟨a,rfl⟩ := h'
  exact h a

theorem sub_run (c : Model) (w : List Letter) (i j : c.Core) :
    run (fun x => c.localBlock x 0) w (c.enter i) (c.enter j) =
      run c.midBlock w i j := by
  induction w generalizing i with
  | nil => simp only [run_nil,Matrix.one_apply,c.enter_eq]
  | cons x w ih =>
    rw [run_cons,run_cons,Matrix.mul_apply,Matrix.mul_apply,sum_inside (c:=c)]
    · exact Finset.sum_congr rfl fun k _ => congrArg (fun z => c.midBlock x i k * z) (ih k)
    intro a
    rw [(c.end_row a).run, Matrix.one_apply_ne (c.interior_enter j a).symm,mul_zero,mul_zero]

theorem original_interior (c : Model) (r : Bool) (i j : c.Core) (n : ℕ) :
    c.run₀ r (c.enter i) (c.enter j) n = c.coreRow (order r n) i j := by
  ext x y
  rw [run₀,c.pass_entry,c.sub_run]
  rfl

#print axioms enter_onto
#print axioms original_interior
end XXZ.StringsIX.Resonance.Model
end
