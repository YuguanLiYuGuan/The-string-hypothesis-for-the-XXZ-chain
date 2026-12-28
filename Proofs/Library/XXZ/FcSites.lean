import XXZ.FcRealization
import XXZ.FcSitesDense
import XXZ.FcSitesShifts

/-! Lifting monic site polynomials to shifts, globally and near the
homogeneous polynomial. The chosen shifts need only tend to zero at
zero site coefficients. -/

noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Step37
open FcWronskian

theorem fcSiteCoordinates_shifts (n : ℕ) (y : Index n → ℂ) :
    fcSiteCoordinates n (fcSiteShifts n y) = y := by
  funext i
  rw [fcSiteCoordinates, fcSiteShifts_prod, fcSitePolynomial, input_low,
    Function.comp_apply, Equiv.symm_apply_apply]

theorem fcSiteCoordinates_surjective (n : ℕ) : Function.Surjective (fcSiteCoordinates n) :=
  fun y => ⟨fcSiteShifts n y, fcSiteCoordinates_shifts n y⟩

/-- Any prescribed neighbourhood of zero shifts covers a neighbourhood
of the homogeneous site coefficients. -/
theorem fcSiteCoordinates_image_mem_nhds (n : ℕ) {U : Set (Fin (2*n) → ℂ)} (hU : U ∈ 𝓝 0) :
    fcSiteCoordinates n '' U ∈ 𝓝 0 := by
  filter_upwards [(fcSiteShifts_tendsto n) hU] with y hy
  exact ⟨fcSiteShifts n y, hy, fcSiteCoordinates_shifts n y⟩

/-- Restricting the shifts to a prescribed neighbourhood is compatible
with excluding the zero set of a nonzero polynomial of the site coefficients. -/
theorem fcSiteShifts_closure_mem_nhds {n : ℕ} {p : MvPolynomial (Index n) ℂ} (hp : p ≠ 0)
    {U : Set (Fin (2*n) → ℂ)} (hU : U ∈ 𝓝 0) :
    closure {y : Index n → ℂ | fcSiteShifts n y ∈ U ∧ MvPolynomial.eval y p ≠ 0} ∈ 𝓝 0 :=
  fc_closure_nonzero_mem_nhds hp (U := fcSiteShifts n ⁻¹' U) ((fcSiteShifts_tendsto n) hU)

end XXZ.Step37
