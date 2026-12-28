/- Port of this project's lean/XXZ/BetheSitePencilExponent.lean to Lean 4.36. -/
import XXZ.BetheRootEliminant
import XXZ.FcLiftedPencil
import XXZ.FcSiteInterpolation

/-! Lifting an affine pencil of site polynomials to the exponent of a site shift. -/
noncomputable section
open Complex Polynomial
open scoped Polynomial

namespace XXZ.Bethe

/-- Affine pencil between the products of the quartics for two lists of site coordinates. -/
def siteExponentPencil {L : ℕ} (a b : Fin L → ℂ) : ℂ[X][X] :=
  liftedSitePencil (∏ i, siteLiftQuartic (a i)) (∏ i, siteLiftQuartic (b i))

private theorem site_quartic_product_monic_degree {L : ℕ} (a : Fin L → ℂ) :
    (∏ i, siteLiftQuartic (a i)).Monic ∧ (∏ i, siteLiftQuartic (a i)).natDegree = 4*L := by
  have hm : ∀ i ∈ Finset.univ, (siteLiftQuartic (a i)).Monic :=
    fun i _ => (siteLiftQuartic_degree_monic _).2
  refine ⟨monic_prod_of_monic _ _ hm, ?_⟩
  rw [natDegree_prod _ _ (fun i hi => (hm i hi).ne_zero)]
  simp [(fun x => (siteLiftQuartic_degree_monic x).1), Nat.mul_comm]

theorem siteExponentPencil_monic_degree {L : ℕ} (a b : Fin L → ℂ) :
    (siteExponentPencil a b).Monic ∧ (siteExponentPencil a b).natDegree = 4*L := by
  obtain ⟨ma, da⟩ := site_quartic_product_monic_degree a
  obtain ⟨mb, db⟩ := site_quartic_product_monic_degree b
  obtain ⟨m,d⟩ := liftedSitePencil_monic_degree ma mb (db.trans da.symm)
  exact ⟨m,d.trans da⟩

/-- In coordinates related by the site quartic, lifting a degree `L` pencil
multiplies its value by `(2*y^2)^L`. -/
theorem siteExponentPencil_eval {L : ℕ} (a b : Fin L → ℂ) (s x y : ℂ)
    (hxy : (siteLiftQuartic x).IsRoot y) :
    ((siteExponentPencil a b).map (evalRingHom s)).eval y =
      (2*y^2)^L * (Lagrange.nodal Finset.univ a +
        C s * (Lagrange.nodal Finset.univ b - Lagrange.nodal Finset.univ a)).eval x := by
  change (siteLiftQuartic x).eval y = 0 at hxy
  rw [siteLiftQuartic_eval] at hxy
  have factor (t : ℂ) : y^4 - 2*t*y^2 + 1 = (2*y^2)*(x-t) := by
    linear_combination hxy
  simp only [siteExponentPencil, liftedSitePencil_eval, eval_add, eval_mul, eval_sub,
    eval_C, eval_prod, siteLiftQuartic_eval, factor, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Lagrange.eval_nodal]
  ring

theorem siteExponentPencil_exp_isRoot {L : ℕ} (a b : Fin L → ℂ) (s : ℂ) (δ : Fin L → ℂ)
    (heq : latticeSitePolynomial δ = Lagrange.nodal Finset.univ a +
      C s * (Lagrange.nodal Finset.univ b - Lagrange.nodal Finset.univ a)) (j : Fin L) :
    ((siteExponentPencil a b).map (evalRingHom s)).IsRoot (exp (δ j)) := by
  change ((siteExponentPencil a b).map (evalRingHom s)).eval (exp (δ j)) = 0
  rw [siteExponentPencil_eval a b s _ _ (cosh_site_quartic _), ← heq]
  change _ * (Lagrange.nodal Finset.univ (fun i => cosh (2*δ i))).eval _ = 0
  rw [Lagrange.eval_nodal_at_node (v := fun i => cosh (2*δ i)) (Finset.mem_univ j), mul_zero]

theorem siteExponentPencil_root_ne_zero {L : ℕ} (a b : Fin L → ℂ) (s y : ℂ)
    (hy : ((siteExponentPencil a b).map (evalRingHom s)).IsRoot y) : y ≠ 0 := by
  rintro rfl
  change ((siteExponentPencil a b).map (evalRingHom s)).eval 0 = 0 at hy
  simp [siteExponentPencil, liftedSitePencil_eval, eval_prod] at hy

theorem siteExponentPencil_one_root {L : ℕ} (a b : Fin L → ℂ) (y : ℂ)
    (hy : ((siteExponentPencil a b).map (evalRingHom 1)).IsRoot y) :
    ∃ i, (siteLiftQuartic (b i)).IsRoot y := by
  change ((siteExponentPencil a b).map (evalRingHom 1)).eval y = 0 at hy
  rw [siteExponentPencil, liftedSitePencil_eval, map_one, one_mul, add_sub_cancel,
    eval_prod, Finset.prod_eq_zero_iff] at hy
  obtain ⟨i, _, hi⟩ := hy
  exact ⟨i, hi⟩

end XXZ.Bethe
