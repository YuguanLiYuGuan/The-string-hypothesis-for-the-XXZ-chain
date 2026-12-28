import StringsIX.ThermoLaw
import StringsIX.ThermoPress
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! At zero interaction the free partition function factors into n copies
of 2 cosh(z/2). Bounded interaction changes the log per site by a uniform
constant independent of z. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Filter Finset Real Bethe XXZ.StringsIX.Thermo
set_option maxHeartbeats 1100000

theorem product_cosh (z : ℝ) (n : ℕ) :
    ∑ x : Word n, exp (z*moment x) = exp (n*log (2*cosh (z/2))) := by
  let f := fun (_ : Fin n) (a : Bool) => exp (z*((if a then (1:ℝ) else 0)-1/2))
  have h (x : Word n) : exp (z*moment x) = ∏ i, f i (x i) := by
    unfold f
    rw [← exp_sum,← Finset.mul_sum, Finset.sum_sub_distrib]
    simp only [moment,numberDown,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring_nf
  have h' (i : Fin n) : ∑ j, f i j = 2*cosh (z/2) := by
    simp only [f,Fintype.sum_bool, ite_true,Bool.false_eq_true, ite_false,cosh_eq]
    ring_nf
  simp_rw [h]
  rw [← Fintype.prod_sum]
  simp only [h',prod_const,card_univ,Fintype.card_fin,exp_nat_mul,
    exp_log (show 0 < 2*cosh (z/2) by positivity)]

theorem pressure_error (b Δ z : ℝ) :
    |pressure b Δ z - log (2*cosh (z/2))| ≤ |b| * (2+5/2*|Δ|) := by
  let A := size b 0 Δ
  rw [show |b| * (2+5/2*|Δ|) = A by simp [A,size,pairBound,abs_mul]; left; ring]
  have h (n : ℕ) (x : Word n) := exp_diagonal_bounds (free_self b 0 Δ n) (free_norm b 0 Δ n) x
  refine le_of_tendsto (((free_pressure b Δ z).sub_const _).abs) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  let w := fun x : Word n => (NormedSpace.exp (freeExponent b 0 Δ n) x x).re
  let P := freeLog b z Δ n
  have hm : ∑ x : Word n, w x * exp (z*moment x) = exp P := by
    calc
      _ = ∑ x : Word n, spinLaw b Δ z n x * exp P := by
        refine sum_congr rfl (fun x _ => ?_)
        rw [prob_formula,mul_assoc,← exp_add,sub_add_cancel]
      _ = _ := by rw [←sum_mul,show (∑ x, spinLaw b Δ z n x) = 1 from
                     diag_sum (free_self _ _ _ _), one_mul]
  have h₁ : exp (-A*n) * ∑ x : Word n, exp (z*moment x) ≤ exp P := by
    rw [← hm,mul_sum]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
      (by simpa only [neg_mul] using (h n x).1) (exp_pos _).le
  have h₂ : exp P ≤ exp (A*n) * ∑ x : Word n, exp (z*moment x) := by
    rw [← hm,mul_sum]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
      (h n x).2 (exp_pos _).le
  rw [product_cosh,← exp_add, exp_le_exp] at h₁ h₂
  change |P/(n:ℝ)-log (2*cosh (z/2))| ≤ A
  have hn' : (0:ℝ)<n := by positivity
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem compare_cosh (b Δ : ℝ) :
    ∃ C : ℝ, ∀ z : ℝ, |pressure b Δ z - log (2*cosh (z/2))| ≤ C :=
  ⟨_,pressure_error b Δ⟩

theorem pressure_at_zero (Δ z : ℝ) : pressure 0 Δ z = log (2*cosh (z/2)) := by
  simpa [sub_eq_zero] using pressure_error 0 Δ z

#print axioms pressure_error
#print axioms pressure_at_zero
#print axioms product_cosh
#print axioms compare_cosh
end XXZ.AnnalsGibbs.Gibbs.Bond
end
