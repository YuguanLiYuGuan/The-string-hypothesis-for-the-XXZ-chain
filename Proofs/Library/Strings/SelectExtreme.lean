import StringsIX.SelectPowers
import StringsIX.SelectRoots
import StringsIX.SelectLog

/-! Exact finite logarithmic potential for the periodic hyperbolic
case, including zeros lost at either cylinder end. There are j at
negative infinity and M-k at positive infinity. All logarithmic
identities are restricted to nonzero values of the Baxter polynomial. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

open Finset
variable {M r j k : ℕ}

/-- The two endpoint kernels are +Re w/2 and -Re w/2. -/
def cylinderSum (M j k : ℕ) (u : Fin r → ℂ) (w : ℂ) :=
  (∑ i, kernel w (u i)) + j * (w.re / 2) + ((M-k:ℕ):ℝ) * (-(w.re / 2))

theorem finite_nonzero {w A y : ℂ} {u : Fin r → ℂ} (hA : A ≠ 0)
    (he : exp (w/2)^M * y = exp w ^ j * (A * ∏ i, (exp w - exp (u i)))) :
    y ≠ 0 ↔ ∀ i, exp w - exp (u i) ≠ 0 := by
  have h₁ := pow_ne_zero M (exp_ne_zero (w/2))
  have h₂ := pow_ne_zero j (exp_ne_zero w)
  constructor
  · intro hy i
    have hn := mul_ne_zero h₁ hy
    rw [he] at hn
    have hp := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).2).2
    exact prod_ne_zero_iff.mp hp i (mem_univ i)
  · intro hd
    have hp : ∏ i, (exp w - exp (u i)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hd i
    have hn := mul_ne_zero h₂ (mul_ne_zero hA hp)
    rw [← he] at hn
    exact (mul_ne_zero_iff.mp hn).2

theorem finite_log (hk : k ≤ M) (hd : k = j+r)
    {w A y : ℂ} {u : Fin r → ℂ} (hA : A ≠ 0)
    (he : exp (w/2)^M * y = exp w ^ j * (A * ∏ i, (exp w - exp (u i)))) (hy : y ≠ 0) :
    Real.log ‖y‖ = Real.log ‖A‖ + (∑ i, (Real.log 2 + (u i).re/2 + source (u i))) +
      cylinderSum M j k u w := by
  have hn := (finite_nonzero hA he).mp hy
  have hp : ∏ i, (exp w - exp (u i)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hn i
  have hh := congrArg Real.log (congrArg norm he)
  rw [log_mul_norm (pow_ne_zero _ (exp_ne_zero _)) hy,
      log_mul_norm (pow_ne_zero _ (exp_ne_zero _)) (mul_ne_zero hA hp),
      log_mul_norm hA hp,log_differences w u hn,
      norm_pow,norm_pow,Real.log_pow,Real.log_pow,norm_exp,norm_exp,Real.log_exp,Real.log_exp,
      div_ofNat_re] at hh
  rw [cylinderSum,Nat.cast_sub hk,hd,Nat.cast_add]
  linear_combination hh

theorem extreme_powers {q : Fin (M+1) → ℂ} (h : homogeneous q ≠ 0) :
    let j := (cylinder q).natTrailingDegree
    let k := (cylinder q).natDegree
    ∃ (r : ℕ) (u : Fin r → ℂ) (C : ℝ), k ≤ M ∧ k = j+r ∧ j+r+(M-k) = M ∧
      (∀ i, -Real.pi < (u i).im ∧ (u i).im ≤ Real.pi) ∧
      (∃ A : ℂ, A ≠ 0 ∧ ∀ w, exp (w/2)^M * homogeneous q w =
        exp w ^ j * (A * ∏ i, (exp w - exp (u i)))) ∧
      (∀ w, homogeneous q w ≠ 0 ↔ ∀ i, exp w ≠ exp (u i)) ∧
      ∀ w, homogeneous q w ≠ 0 →
        Real.log ‖homogeneous q w‖ = C + cylinderSum M j k u w := by
  obtain ⟨r,A,u,hA,hd,hu,he⟩ := finite_roots (cylinder_ne h)
  have hk := cylinder_degree q
  have hi (w : ℂ) := (cylinder_eval q w).symm.trans (he w)
  refine ⟨r,u,_,hk,hd,?_,hu,⟨A,hA,hi⟩,?_,fun w hw => finite_log hk hd hA (hi w) hw⟩
  · rw [← hd,Nat.add_sub_of_le hk]
  intro w
  simp only [finite_nonzero hA (hi w),sub_ne_zero]

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.finite_nonzero
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.finite_log
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.extreme_powers
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
