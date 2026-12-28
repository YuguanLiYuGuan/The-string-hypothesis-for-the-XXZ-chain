import XXZ.FcSites
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Density in shift space. A polynomial in site coefficients vanishing
on a neighbourhood in shift space vanishes on the entire space by
analytic continuation. Surjectivity then forces the polynomial to vanish. -/

noncomputable section
open Filter Polynomial
open scoped Topology
namespace XXZ.Step37
open FcWronskian

theorem fcSiteCoordinates_analyticAt (n : ℕ) (θ : Fin (2*n) → ℂ) :
    AnalyticAt ℂ (fcSiteCoordinates n) θ := by
  let r (δ : Fin (2*n) → ℂ) (j : Fin (2*n)) := Complex.sinh (δ j) ^ 2
  have hδ (j : Fin (2*n)) : AnalyticAt ℂ (fun δ : Fin (2*n) → ℂ => δ j) θ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (2*n) => ℂ) j).analyticAt θ
  have hr (j : Fin (2*n)) : AnalyticAt ℂ (fun δ => r δ j) θ :=
    (Complex.analyticAt_sinh.comp (hδ j)).pow 2
  let P : (MvPolynomial (Fin (2*n)) ℂ)[X] :=
    ∏ j : Fin (2*n), (X - C (MvPolynomial.X j))
  apply AnalyticAt.pi (f := fun i δ => fcSiteCoordinates n δ i)
  intro i
  have h := AnalyticAt.aeval_mvPolynomial (f := r) hr (P.coeff (finSumFinEquiv i).val)
  simpa only [MvPolynomial.aeval_eq_eval, P, ← coeff_map, Polynomial.map_prod,
    Polynomial.map_sub, map_C, map_X, MvPolynomial.eval_X] using! h

theorem fcSiteCoordinates_dense {n : ℕ} {p : MvPolynomial (Index n) ℂ} (hp : p ≠ 0) :
    Dense {θ | MvPolynomial.eval (fcSiteCoordinates n θ) p ≠ 0} := by
  let f := fun θ => MvPolynomial.eval (fcSiteCoordinates n θ) p
  have hf : AnalyticOnNhd ℂ f Set.univ := fun θ _ =>
    (AnalyticOnNhd.eval_mvPolynomial p _ (Set.mem_univ _)).comp (fcSiteCoordinates_analyticAt n θ)
  intro θ
  apply mem_closure_iff_frequently.mpr
  intro h
  have he : f =ᶠ[𝓝 θ] (fun _ => 0) := h.mono fun _ hx => not_not.mp hx
  have hz := hf.eq_of_eventuallyEq analyticOnNhd_const he
  apply hp
  apply MvPolynomial.funext
  intro y
  obtain ⟨δ,rfl⟩ := fcSiteCoordinates_surjective n y
  exact (congrFun hz δ).trans (map_zero _).symm

end XXZ.Step37
