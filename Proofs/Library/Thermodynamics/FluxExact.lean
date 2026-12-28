import XXZ.PhaseFourFluxRead
import XXZ.PhaseFourSiteJacLayout

/-! Keep the true near-neighbour distance inside the finite determinant.
Only its quotient by the linear string gap is logarithmically bounded. -/
noncomputable section
open Finset Real
namespace XXZ.Step70.Volume
open Step68.Shift Angles
variable {n q b p a : ℕ} {w : Window n q b p a}
namespace Window

theorem origin_factors (h : Function.Injective w.root) (i : Fin q) :
    w.originLog i = ∑ j ∈ univ.erase i, log ‖w.root j-w.root i‖ := by
  unfold originLog denominator
  rw [norm_prod,log_prod (fun j hj => norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr (h.ne (ne_of_mem_erase hj).symm)))]
  exact sum_congr rfl fun j _ => by rw [norm_sub_rev]

set_option maxHeartbeats 800000 in
theorem shift_factors {i : Fin q} {e : Bool}
    (h₀ : 1+y w.η (w.v i) e ≠ 0)
    (h : ∀ j ≠ i, w.root j ≠ z w.η (w.v i) e) :
    w.shiftLog w.cost i e = log ‖1+y w.η (w.v i) e‖ +
      (∑ j ∈ univ.erase i, log ‖w.root j-z w.η (w.v i) e‖) + w.cost i e := by
  have h₁ (j) (hj : j ∈ univ.erase i) : z w.η (w.v i) e-base (w.v j) ≠ 0 :=
    sub_ne_zero.mpr (h j (ne_of_mem_erase hj)).symm
  unfold shiftLog omitted
  simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,norm_mul]
  rw [Real.log_mul (norm_ne_zero_iff.mpr h₀) (norm_ne_zero_iff.mpr (prod_ne_zero_iff.mpr h₁)),
    norm_prod,log_prod (fun j hj => norm_ne_zero_iff.mpr (h₁ j hj))]
  apply congrArg (· + w.cost i e)
  apply congrArg (log ‖1+y w.η (w.v i) e‖ + ·)
  exact sum_congr rfl fun j _ => by rw [norm_sub_rev]; rfl

theorem adj_factors {i j : Fin q} {e : Bool} {γ : ℂ} {K : ℝ} (hij : j ≠ i)
    (h₀ : 1+y w.η (w.v i) e ≠ 0)
    (h : ∀ k ≠ i, w.root k ≠ z w.η (w.v i) e)
    (hc : w.cost i e = -log ‖γ‖) (hγ : γ ≠ 0)
    (hy : |log ‖1+y w.η (w.v i) e‖| ≤ K)
    (hd : |log ‖(w.root j-z w.η (w.v i) e)/γ‖| ≤ K) :
    |w.shiftLog w.cost i e - ∑ k ∈ (univ.erase i).erase j,
      log ‖w.root k-z w.η (w.v i) e‖| ≤ 2*K := by
  rw [norm_div,Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (h j hij)))
    (norm_ne_zero_iff.mpr hγ)] at hd
  rw [shift_factors h₀ h,hc,←add_sum_erase _ _ (mem_erase.mpr ⟨hij,mem_univ _⟩)]
  rw [abs_le] at hy hd ⊢
  constructor <;> linarith

theorem side_factors {i : Fin q} {e : Bool} {K : ℝ}
    (h₀ : 1+y w.η (w.v i) e ≠ 0)
    (h : ∀ k ≠ i, w.root k ≠ z w.η (w.v i) e)
    (hc : w.cost i e = 0)
    (hy : |log ‖1+y w.η (w.v i) e‖| ≤ K) :
    |w.shiftLog w.cost i e - ∑ k ∈ univ.erase i,
      log ‖w.root k-z w.η (w.v i) e‖| ≤ K := by
  rwa [shift_factors h₀ h,hc,add_zero,add_sub_cancel_right]

end Window
end XXZ.Step70.Volume
end

