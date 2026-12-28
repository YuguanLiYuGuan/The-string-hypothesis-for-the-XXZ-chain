import StringsIX.CenterResult
import Mathlib.Analysis.Complex.Liouville

/-! Cauchy estimates in conditional absolute mean. A single scalar
functional attains the norm at the derivative, so one need not
interchange a supremum and a Gibbs average. -/
noncomputable section
namespace XXZ.StringsIX
open Filter Finset Complex Metric
open scoped Topology ComplexConjugate
set_option maxHeartbeats 600000

theorem norm_phase (z : ℂ) :
    ∃ v : ℂ, ‖v‖ ≤ 1 ∧ v * z = (‖z‖:ℂ) := by
  by_cases hz : z = 0
  · exact ⟨0,by simp,by simp [hz]⟩
  have hp := norm_pos_iff.mpr hz
  have hn : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  refine ⟨conj z / (‖z‖:ℂ),?_,?_⟩
  · rw [norm_div,norm_conj,Complex.norm_real,Real.norm_of_nonneg hp.le,div_self hp.ne']
  rw [div_mul_eq_mul_div,mul_comm,Complex.mul_conj',sq,mul_div_cancel_right₀ _ hn]

theorem mean_cauchy {ι : Type} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (F : ι → ℂ → ℂ) {R A : ℝ} (hr : 0 < R)
    (hd : ∀ i, DifferentiableOn ℂ (F i) (closedBall (0:ℂ) R))
    (h : ∀ x ∈ sphere (0:ℂ) R, ∑ i, w i * ‖F i x‖ ≤ A) :
    ∑ i, w i * ‖deriv (F i) 0‖ ≤ A / R := by
  choose v hv he using fun i => norm_phase (deriv (F i) 0)
  let G := fun x => ∑ i, ((w i:ℂ)*v i) * F i x
  have hd' : DifferentiableOn ℂ G (closedBall (0:ℂ) R) :=
    DifferentiableOn.fun_sum fun i _ => (hd i).const_mul _
  have hb : ‖deriv G 0‖ ≤ A / R := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
      (hd'.diffContOnCl_ball Set.Subset.rfl) ?_
    intro x hx
    apply (norm_sum_le _ _).trans
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (h x hx)
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw i)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (hw i) (hv i)) (norm_nonneg _)
  have hg : HasDerivAt G (∑ i, ((w i:ℂ)*v i) * deriv (F i) 0) 0 :=
    HasDerivAt.fun_sum fun i _ => ((hd i).differentiableAt
      (closedBall_mem_nhds (0:ℂ) hr)).hasDerivAt.const_mul _
  rw [hg.deriv] at hb
  simp only [mul_assoc,he,← Complex.ofReal_mul,← Complex.ofReal_sum,
    Complex.norm_real] at hb
  exact (Real.le_norm_self _).trans hb

#print axioms mean_cauchy
end XXZ.StringsIX
end
