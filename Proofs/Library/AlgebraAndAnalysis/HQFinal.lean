import XXZ.Paper93BHQBranches
import XXZ.Paper93BHSStrip

/-! Appendix A.1. One formula serves for the strip bound on all
ordered sites and the quadratic root bound on the homogeneous chain.
Take the coefficient entrywise, including the leading identity matrix. -/
noncomputable section
open Complex Polynomial Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Paper93B.HQ
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Site.Fusion Step65.Det
variable {n : ℕ} {P : Formula n}

def coefficient (P : Formula n) (j : ℕ) (p : ℂ × FcSite n) : FcMat n :=
  fun s t => (entry n 1 (fun i => HS.first P p.2 i p.1) s t).coeff j

theorem low (P : Formula n) (j : Fin n) :
    coefficient P j.val = fun p => HS.first P p.2 j p.1 := by
  funext p
  apply Matrix.ext
  intro s t
  exact input_low n _ _ j

theorem leading (P : Formula n) : coefficient P n = fun _ => 1 := by
  funext p
  apply Matrix.ext
  intro s t
  rw [coefficient,entry,input_top,one_smul]

theorem high (P : Formula n) {j : ℕ} (hj : n < j) :
    coefficient P j = fun _ => 0 := by
  funext p
  apply Matrix.ext
  intro s t
  exact input_high n _ _ j hj

theorem coefficient_strip (hn : 1 ≤ n) (hP : UnscaledRead P)
    (he : ∀ z, Pivots n z → ∀ θ, Eligible P z θ)
    (j : ℕ) (θ : FcSite n) (hθ : ∀ i, ‖θ i‖ ≤ 1/8) :
    AnalyticOnNhd ℂ (fun z => coefficient P j (z,θ)) Set.univ ∧
    ∀ z : ℂ, |z.re| ≤ 1/(256*n) →
      ‖Matrix.toEuclideanCLM (𝕜:=ℂ) (coefficient P j (z,θ))‖ ≤ Real.exp (279*n) := by
  rcases lt_trichotomy j n with h|rfl|h
  · rw [show coefficient P j = _ from low P ⟨j,h⟩]
    refine ⟨?_,fun _ hz => HS.op_strip hn hP he hθ _ hz⟩
    intro z _
    by_cases hi : z.re = 0
    · exact (HS.first_axis hn hP hi hθ ⟨j,h⟩).1
    exact Bethe.matrix_analyticAt_of_entries fun s t =>
      HS.fill_regular (Step65.Station.analytic_entry
        ((he z (HS.off_axis n hi) θ).2 (.inl ⟨j,h⟩)) s t)
  · rw [leading]
    refine ⟨analyticOnNhd_const,?_⟩
    intro z _
    rw [map_one]
    exact ContinuousLinearMap.norm_id_le.trans (Real.one_le_exp_iff.mpr (by positivity))
  rw [high P h]
  refine ⟨analyticOnNhd_const,?_⟩
  intro z _
  rw [map_zero,norm_zero]
  positivity

theorem alg_Q (hn : 1 ≤ n) :
    ∃ P : Formula n, UnscaledRead P ∧
      (∀ z, Pivots n z → ∀ θ, Eligible P z θ) ∧
      (∀ θ : FcSite n, ∀ j : Fin n, ∀ z,
        (fun w => recovered P (w,θ) (.inl j)) =ᶠ[𝓝[≠] z] HS.first P θ j) ∧
      coefficient P n = (fun _ => 1) ∧
      (∀ j : ℕ, ∀ θ : FcSite n, (∀ i, ‖θ i‖ ≤ 1/8) →
        AnalyticOnNhd ℂ (fun z => coefficient P j (z,θ)) Set.univ ∧
        ∀ z : ℂ, |z.re| ≤ 1/(256*n) →
          ‖Matrix.toEuclideanCLM (𝕜:=ℂ) (coefficient P j (z,θ))‖ ≤ Real.exp (279*n)) ∧
      (∀ α : ℂ, α.re = 0 → ∀ r : ℂ,
        (evaluate n n 1 (fun j => HS.first P 0 j α) r).det = 0 →
        ‖r‖ ≤ (16*(4*Real.exp 4))*(n:ℝ)^2) ∧
      (∀ α : ℂ, α.re = 0 → ∀ v : Word n → ℂ, v ≠ 0 → ∀ a : Fin n → ℂ,
        (∀ j, HS.first P 0 j α *ᵥ v = a j • v) →
        ∀ r : ℂ, (input n 1 a).IsRoot r → ‖r‖ ≤ (16*(4*Real.exp 4))*(n:ℝ)^2) := by
  obtain ⟨P,hP,he,_⟩ := HS.strip_Q hn
  exact ⟨P,hP,he,HS.first_germ P,leading P,coefficient_strip hn hP he,
    fun _ hi _ hr => actual_det_root hn hP hi hr,
    fun _ hi _ hv _ ha _ hr => actual_scalar_root hn hP hi hv ha hr⟩

end XXZ.Paper93B.HQ
