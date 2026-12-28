import XXZ.PhaseFourMinorPrincipal
/-! Exact spacing accounting at the two matched evaluation sites. -/
noncomputable section
open Polynomial Finset Real
namespace XXZ.Step70.Volume
open Step68.Shift
variable {n q b p a : ℕ}
namespace Window
variable (w : Window n q b p a)


def order : ((Fin p ⊕ Fin p) ⊕ Fin a) ≃ Fin q × Bool := w.pairs.trans w.enum

def cost (i : Fin q) (e : Bool) :=
  let g := fun j => -log ‖w.γ j‖
  Sum.elim (Sum.elim g g) (fun _ => (0:ℝ)) (w.order.symm (i,e))

theorem cost_eq (h : ∀ j, w.γ j ≠ 0) :
    ∑ i, (w.cost i true+w.cost i false) = -2 * log w.pairFactor := by
  let g := fun j => -log ‖w.γ j‖
  let f : (Fin p ⊕ Fin p) ⊕ Fin a → ℝ := Sum.elim (Sum.elim g g) (fun _ => 0)
  have hx := w.order.symm.sum_comp f
  rw [Fintype.sum_prod_type,Fintype.sum_sum_type,Fintype.sum_sum_type] at hx
  simp only [Fintype.sum_bool, f, Sum.elim_inl, Sum.elim_inr, sum_const_zero, add_zero] at hx
  unfold pairFactor
  rw [log_prod (fun j _ => norm_ne_zero_iff.mpr (h j))]
  change (∑ i, (f (w.order.symm (i,true))+f (w.order.symm (i,false)))) = _
  rw [hx]
  simp only [g,sum_neg_distrib]
  ring

theorem cost_pair (j : Fin p) {i k : Fin q}
    (hi : w.order (.inl (.inl j)) = (i,true)) (hk : w.order (.inl (.inr j)) = (k,false)) :
    w.cost i true = w.cost k false := by simp [cost,←hi,←hk]

theorem cost_endpoint (j : Fin a) {i : Fin q} {e : Bool}
    (hi : w.order (.inr j) = (i,e)) : w.cost i e = 0 := by simp [cost,←hi]

theorem measured (he : w.Equations) (hc : center w.η w.v ≠ 0)
    (hr : Function.Injective w.root) (hg : ∀ j, w.γ j ≠ 0) :
    w.mainTerm = ∑ i, w.localSum w.cost i :=
  w.exact_principal he hc hr _ (w.cost_eq hg)

end Window
end XXZ.Step70.Volume
end
