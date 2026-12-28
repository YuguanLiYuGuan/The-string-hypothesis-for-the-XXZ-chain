import StringsIX.SelectPerturb

/-! At any one spectral point off the imaginary axis, the product
multiplier of the open chain is nontrivial for all sufficiently close
distinct values of the first boundary field. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

open Finset
variable {t b d : ℝ} {v : ℂ} {s : ℕ}

def boundary (t d : ℝ) (z u : ℂ) :=
  (cosh u - 2*z*sinh u / sinh (I*t)) * Q.boundary sinh cosh (I*t) d u

def root (t : ℝ) (v : ℂ) := cosh v * sinh (I*t) / (2*sinh v)

theorem root_zero (hn : sinh (I*t) ≠ 0) (hv : v.re ≠ 0) (d : ℝ) :
    boundary t d (root t v) v = 0 := by
  have hh := Step61.Site.Fusion.sinh_off hv
  unfold boundary root
  apply mul_eq_zero_of_left
  field_simp
  ring

theorem reflected (hn : sinh (I*t) ≠ 0) (hv : v.re ≠ 0) (d : ℝ)
    (u : ℂ) (hu : u.re = v.re) : boundary t d (root t v) (-u) ≠ 0 := by
  have hh := Step61.Site.Fusion.sinh_off hv
  refine mul_ne_zero ?_ ((Ends.mk t 0 d).b_ne d (by simp [hu,hv] : (-u).re ≠ 0))
  rw [cosh_neg,sinh_neg,root]
  intro he
  have hne : (u+v).re ≠ 0 := by rw [add_re,hu,← two_mul]; exact mul_ne_zero two_ne_zero hv
  apply Step61.Site.Fusion.sinh_off hne
  rw [sinh_add]
  field_simp at he
  linear_combination he

def productAt (t d : ℝ) (s : ℕ) (v : ℂ) (f : ℂ → ℂ) (z : ℂ) :=
  ∏ j ∈ range s, boundary t d z (f ((Ends.mk t 0 d).u v j))

theorem boundary_analytic (t d : ℝ) (u z : ℂ) :
    AnalyticAt ℂ (fun w => boundary t d w u) z := by
  have c (a : ℂ) : AnalyticAt ℂ (fun _ : ℂ => a) z := analyticAt_const
  have hh := (c (cosh u)).sub ((((c 2).mul analyticAt_id).mul (c (sinh u))).mul (c (sinh (I*t))⁻¹))
  simp only [boundary,div_eq_mul_inv]
  exact hh.mul (c (Q.boundary sinh cosh (I*t) d u))

theorem productAt_analytic (t d : ℝ) (s : ℕ) (v : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    AnalyticAt ℂ (productAt t d s v f) z :=
  Finset.analyticAt_fun_prod (range s) fun j _ =>
    boundary_analytic t d (f ((Ends.mk t 0 d).u v j)) z

theorem perturb_field (hn : sinh (I*t) ≠ 0) (hv : v.re ≠ 0) (hs : 0 < s) (b d : ℝ) :
    ∀ᶠ r in 𝓝[≠] b, (Ends.mk t r d).r v s ≠ 1 := by
  have hnz : productAt t d s v id (root t v) ≠ productAt t d s v Neg.neg (root t v) := by
    have h0 : productAt t d s v id (root t v) = 0 := by
      apply prod_eq_zero (mem_range.mpr hs)
      rw [Ends.u_zero,id_eq,root_zero hn hv]
    rw [h0]
    exact Ne.symm (prod_ne_zero_iff.mpr fun j _ => reflected hn hv d _ (Ends.u_re _ v j))
  filter_upwards [perturb (productAt_analytic t d s v id)
    (productAt_analytic t d s v Neg.neg) hnz b] with r hr
  unfold Ends.r
  rw [prod_div_distrib,Ne,div_eq_iff (prod_ne_zero_iff.mpr fun j _ =>
    (Ends.mk t r d).reflected_ne hv j),one_mul]
  exact hr

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.root_zero
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.reflected
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.perturb_field
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
