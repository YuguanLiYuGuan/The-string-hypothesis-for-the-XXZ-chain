import XXZ.PhaseThreeShiftZero
import XXZ.PhaseThreeAuxPairEval

/-! Step 60 finitebranch §1. The shifted determinant with the
polynomial factor 1+y included has degree at most deg q + deg r. -/
noncomputable section
open Polynomial Complex Filter Finset
open scoped Topology
namespace XXZ.Step60.Fusion
open Step37 FcWronskian Step61.Auxiliary

def W (η : ℂ) (q r : ℂ[X]) :=
  ∑ i ∈ range (q.natDegree+1), ∑ j ∈ range (r.natDegree+1),
    C (q.coeff i * r.coeff j) * diffK (cosh η) i j

theorem W_le {η : ℂ} (hn : sinh η ≠ 0) (q r : ℂ[X]) :
    (W η q r).natDegree ≤ q.natDegree + r.natDegree := by
  have he : exp η ≠ exp (-η) := by
    intro h
    exact hn (by rw [sinh,h]; ring)
  have hp : exp η * exp (-η) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi =>
    natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_C_mul_le _ _).trans ?_
  rw [mem_range] at hi hj
  exact (diffK_head (two_cosh η) hp he i j).1.trans (by omega)

theorem W_eval (η : ℂ) (q r : ℂ[X]) (u : ℂ) :
    (s (u+η/2)-s (u-η/2)) * (W η q r).eval (s u) =
      (1+s u)*(q.eval (s (u+η/2))*r.eval (s (u-η/2)) -
        q.eval (s (u-η/2))*r.eval (s (u+η/2))) := by
  let v := s (u+η/2)
  let w := s (u-η/2)
  have h (i j : ℕ) := (kernels_eval (argSum_eval u η) (argProd_eval u η) i j).2
  have e (P : ℂ[X]) (z : ℂ) :
      P.eval z = ∑ i ∈ range (P.natDegree+1), P.coeff i * z^i :=
    by rw [eval_eq_sum_range]
  rw [e q v,e q w,e r v,e r w]
  simp only [W,eval_finsetSum,eval_mul,eval_C]
  rw [sum_mul,sum_mul,← sum_sub_distrib,mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold v w
  linear_combination q.coeff i * r.coeff j * h i j

def detShift (η : ℂ) (q r : ℂ[X]) (u : ℂ) :=
  q.eval (s (u+η/2))*r.eval (s (u-η/2)) - q.eval (s (u-η/2))*r.eval (s (u+η/2))

theorem W_det (η : ℂ) (q r : ℂ[X]) (u : ℂ) :
    cosh u * detShift η q r u = 2*sinh u*sinh η*(W η q r).eval (s u) := by
  have hi := W_eval η q r u
  rw [two_shifts,cosh_shift] at hi
  unfold detShift
  by_cases hc : cosh u = 0
  · have he := sub_eq_zero.mp (show s (u+η/2) - s (u-η/2) = 0 by
      rw [two_shifts,hc];ring)
    -- At cosh u=0 the divided difference is regular and 1+y=0.
    have hx : (W η q r).eval (s u) = 0 := by
      unfold W
      simp only [eval_finsetSum,eval_mul]
      refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
      have hh (d : ℕ) : (XXZ.Step61.Auxiliary.neg (cosh η) d).eval (s u) = 0 := by
        unfold XXZ.Step61.Auxiliary.neg
        induction d using Nat.twoStepInduction with
        | zero => simp [lucas]
        | one => rw [lucas,eval_add,eval_one,eval_X,cosh_shift,hc];simp
        | more d h₀ h₁ => simp [lucas,h₀,h₁]
      unfold diffK
      split <;> simp [hh]
    rw [hc,hx]; ring
  apply mul_left_cancel₀ hc
  linear_combination -hi

end XXZ.Step60.Fusion

