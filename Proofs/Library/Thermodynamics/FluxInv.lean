import XXZ.PhaseFourFluxExact
import XXZ.PhaseFourGAngleGapTrace

/-! Bound a deleted diagonal interpolation factor using the same
estimate as for omitted roots. At the deleted index only, choose one
of two angles whose distance to the test point is at least 1/2. -/
noncomputable section
open Finset Real
namespace XXZ.Step70.Volume
open Step68.Shift Angles
variable {n q b p a : ℕ} {w : Window n q b p a}

open Filter
open scoped Topology

namespace Slice

theorem avoid (x : ℝ) (z : ℂ) : ∃ θ : ℝ, 1/2 ≤ ‖detX x θ-z‖ := by
  have h : detX x 0 - detX x π = (Real.cosh x:ℂ) := by
    rw [Gaps.detX_cosh,Gaps.detX_cosh,Complex.ofReal_zero,zero_mul,add_zero,
      Complex.cosh_add_pi_mul_I,Complex.ofReal_cosh]
    ring
  have ht := norm_sub_le (detX x 0-z) (detX x π-z)
  rw [sub_sub_sub_cancel_right,h,Complex.norm_real,Real.norm_of_nonneg (Real.cosh_pos _).le] at ht
  by_cases hv : 1/2 ≤ ‖detX x 0-z‖
  · exact ⟨0,hv⟩
  exact ⟨π,by linarith [Real.one_le_cosh x]⟩

theorem compare_inverse {d : ℝ} {x y z : ℂ} (hd : 0 < d)
    (h : d ≤ ‖x-z‖) (he : ‖x-y‖ ≤ d/2) :
    d/2 ≤ ‖y-z‖ ∧ -log ‖x-z‖ ≤ |normalizedLog y z| + 1 := by
  have hp : 0 < ‖x-z‖ := hd.trans_le h
  have hm : 1 ≤ rootScale z := le_max_left _ _
  have ht := abs_le.mp (abs_norm_sub_norm_le (x-z) (y-z))
  rw [sub_sub_sub_cancel_right] at ht
  have hv : d/2 ≤ ‖y-z‖ := by linarith
  have hu : 0 < ‖y-z‖ := (half_pos hd).trans_le hv
  have hb : ‖y-z‖ ≤ exp 1 * ‖x-z‖ := by
    linarith [mul_le_mul_of_nonneg_right (add_one_le_exp 1) hp.le]
  have hc := log_le_log hu hb
  rw [Real.log_mul (exp_pos _).ne' hp.ne', Real.log_exp] at hc
  refine ⟨hv,?_⟩
  unfold normalizedLog
  rw [Real.log_div hu.ne' (zero_lt_one.trans_le hm).ne']
  linarith [neg_le_abs (log ‖y-z‖ - log (rootScale z)),log_nonneg hm]

theorem inverse_bound {r : Fin q → ℂ} {x φ : Fin q → ℝ} {d η : ℝ}
    (i : Fin q) (hd : 0 < d) (hd' : d ≤ 1) (hh : q ≤ n)
    (hs : ∀ j ≠ i, d ≤ ‖r j-r i‖)
    (he : ∀ j, ‖r j - detX (x j) (φ j)‖ ≤ d/2)
    (hb : ∀ θ : Fin q → ℝ, (∀ j ∈ univ, d/2 ≤ ‖detX (x j) (θ j) - r i‖) →
      (∑ j, |normalizedLog (detX (x j) (θ j)) (r i)|) ≤ η*n) :
    ‖(denominator r i)⁻¹‖ ≤ exp ((η+1)*n) := by
  obtain ⟨a,ha⟩ := avoid (x i) (r i)
  let θ := Function.update φ i a
  have hu (j) (hj : j ≠ i) :
      d/2 ≤ ‖detX (x j) (θ j) - r i‖ ∧
      -log ‖r j-r i‖ ≤ |normalizedLog (detX (x j) (θ j)) (r i)| + 1 := by
    rw [show θ j = φ j from Function.update_of_ne hj _ _]
    exact compare_inverse hd (hs j hj) (he j)
  have h₀ := hb θ (fun j _ => by
    by_cases h : j=i
    · subst j
      simp only [θ,Function.update_self]
      linarith only [ha,hd']
    exact (hu j h).1)
  let f (j : Fin q) := |normalizedLog (detX (x j) (θ j)) (r i)| + 1
  have hi : ∑ j ∈ univ.erase i, -log ‖r j-r i‖ ≤ (η+1)*n := by
    refine (sum_le_sum (g:=f) fun j hj => (hu j (ne_of_mem_erase hj)).2).trans ?_
    apply (sum_le_sum_of_subset_of_nonneg (erase_subset i univ) (fun j _ _ =>
      show 0 ≤ f j by unfold f;positivity)).trans
    simp only [f,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    linarith [show (q:ℝ) ≤ n by exact_mod_cast hh]
  have hN (j) (hj : j ∈ univ.erase i) : ‖r i-r j‖ ≠ 0 := by
    rw [norm_sub_rev]
    exact (hd.trans_le (hs j (ne_of_mem_erase hj))).ne'
  rw [denominator,norm_inv,norm_prod,← Real.log_le_iff_le_exp (inv_pos.mpr
    (lt_of_le_of_ne (by positivity) (prod_ne_zero_iff.mpr hN).symm)),Real.log_inv,
    Real.log_prod hN]
  simpa only [sum_neg_distrib, norm_sub_rev (r i)] using hi

end Slice
end XXZ.Step70.Volume
end

