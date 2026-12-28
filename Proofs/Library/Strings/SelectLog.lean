import StringsIX.SelectFixed

/-! The finite part of the logarithmic potential. The normalization
depends on the source root u only, and therefore contributes to the
single additive constant. The sign at each end will be tracked by
the lowest and highest powers separately. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

open Finset
variable {r : ℕ}

def source (u : ℂ) := |u.re| / 2 - Real.log 2

def kernel (w u : ℂ) := Real.log ‖sinh ((w-u)/2)‖ - source u

theorem log_mul_norm {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log ‖x*y‖ = Real.log ‖x‖ + Real.log ‖y‖ := by
  rw [norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy)]

theorem log_prod_norm {f : Fin r → ℂ} (hf : ∀ i, f i ≠ 0) :
    Real.log ‖∏ i, f i‖ = ∑ i, Real.log ‖f i‖ := by
  rw [Complex.norm_prod,Real.log_prod (fun i _ => norm_ne_zero_iff.mpr (hf i))]

theorem difference (w u : ℂ) :
    exp w - exp u = 2 * exp ((w+u)/2) * sinh ((w-u)/2) := by
  have ha : exp ((w+u)/2) * exp ((w-u)/2) = exp w := by
    rw [← exp_add]; congr 1; ring
  have hb : exp ((w+u)/2) * exp (-((w-u)/2)) = exp u := by
    rw [← exp_add]; congr 1; ring
  rw [sinh]
  linear_combination hb-ha

theorem log_difference (w u : ℂ) (h : exp w - exp u ≠ 0) :
    Real.log ‖exp w - exp u‖ =
      w.re/2 + kernel w u + (Real.log 2 + u.re/2 + source u) := by
  rw [difference] at h ⊢
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp h
  rw [log_mul_norm ha hb,log_mul_norm two_ne_zero (exp_ne_zero _),
    Complex.norm_ofNat,Complex.norm_exp,Real.log_exp,kernel]
  simp only [div_ofNat_re,add_re]
  ring

theorem log_differences (w : ℂ) (u : Fin r → ℂ) (h : ∀ i, exp w - exp (u i) ≠ 0) :
    Real.log ‖∏ i, (exp w - exp (u i))‖ =
      r * (w.re/2) + ∑ i, kernel w (u i) +
        ∑ i, (Real.log 2 + (u i).re/2 + source (u i)) := by
  rw [log_prod_norm h]
  simp only [fun i => log_difference w (u i) (h i),sum_add_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.log_mul_norm
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.log_prod_norm
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.difference
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.log_difference
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.log_differences
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
