import XXZ.Paper93BFlatMain
import XXZ.PhaseFourDetAwayMatch
import XXZ.PhaseFourSiteNodeRapid

/-! Proposition 2.2. The excluded values are tested using the same ψ
as in Lemma 2.1. The expressions of Step61 use evaluation of τ,
with the denominator cleared *before* specializing the spectral variable. -/
noncomputable section
open Polynomial Complex Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Paper93B.GA
open Step33 Step37 FcWronskian Step60.Fusion Step61.Site Bethe
variable {n : ℕ} {η : ℂ} {θ : FcSite n}

theorem pivots (h : Flat.Regular n (2*cosh η)) : Step65.Det.Pivots n η := by
  refine ⟨h.sinh_ne,fun k hk hn => ?_⟩
  have ht := h.exp_allowed.pivot k hk hn
  rw [inv_pow,← exp_nat_mul,← exp_neg,← two_sinh] at ht
  exact right_ne_zero_of_mul ht

theorem both_pivots (h : Flat.Regular n (2*cosh η)) (j : Fin n) :
    IsUnit (2 - exp η ^ (2*(n-j.val)) - (exp η ^ (2*(n-j.val)))⁻¹) ∧
    IsUnit (((exp η ^ (n-j.val))⁻¹ - exp η ^ (n-j.val)) / (exp η - (exp η)⁻¹)) ∧
    AnalyticAt ℂ (fun z => (Step61.Site.Ray.qPivot j z)⁻¹) η ∧
    AnalyticAt ℂ (fun z => (Step61.Site.pivot j z)⁻¹) η := by
  have hp := pivot_all (pivots h)
  rw [Nat.mul_sub_left_distrib]
  exact ⟨isUnit_iff_ne_zero.mpr (Step61.Site.Ray.qPivot_ne j (hp j)),
    isUnit_iff_ne_zero.mpr (hp j),
    (Step61.Site.Ray.scalar_qPivot j).2 η h.sinh_ne hp,
    (scalar_pivot j).2 η h.sinh_ne hp⟩

/-- One formula, regular at every nonexceptional complex parameter,
for all ordered sites, without simplicity of the spectrum. -/
theorem recovery (n : ℕ) : ∃ P : Formula n, UnscaledRead P ∧
    ∀ η : ℂ, Flat.Regular n (2*cosh η) → ∀ θ : FcSite n,
      Eligible P η θ ∧
      (∀ i j, Commute (recovered P (η,θ) i) (recovered P (η,θ) j)) ∧
      (∀ j, (Universal.fixed n (cosh η) j).matrix (recovered P (η,θ)) =
        fcSiteCoordinates n θ j • (1:FcMat n)) ∧
      ∀ τ : ℂ → ℂ, JointCharacter n η θ τ → ∀ w : Index n → ℂ,
        ScalarEquation n η θ w τ ↔ scalarOutput P η θ τ = w := by
  obtain ⟨P,hP,hE⟩ := regular_read n
  refine ⟨P,hP,fun z hz φ => ?_⟩
  have hp := pivot_all (pivots hz)
  have he := hE z hz.sinh_ne hp φ
  exact ⟨he,fun i j => applied_commute (P i) (P j) hz.sinh_ne φ,
    hP.site_equation he,fun τ ht w =>
      ⟨hP z hz.sinh_ne hp φ w τ ht,fun hw => hw ▸ hP.solution he ht⟩⟩

/-- The exact monic equation and the cleared Baxter formula on each
nonzero simultaneous eigenvector. The solution is unique. -/
theorem baxter (h : Flat.Regular n (2*cosh η)) (θ : FcSite n)
    {v : Word n → ℂ} (hv : v ≠ 0) {τ : ℂ → ℂ}
    (he : ∀ u, inhomogeneousSectorTransfer (2*n) n η θ u *ᵥ v = τ u • v) :
    ∃! w : Index n → ℂ,
      site n (cosh η) w = ∏ i, (X - C (sinh (θ i)^2)) ∧
      ∀ u : ℂ, τ u * (sinh (2*u+η)*sinh η^(2*(2*n))) *
          (Q n w).eval (s (u+η/2)) =
        2*sinh (u+η)*cosh u*(∏ i, (s (u+η)-s (θ i))) * (Q n w).eval (s (u-η/2)) +
        2*sinh u*cosh (u+η)*(∏ i, (s u-s (θ i))) * (Q n w).eval (s (u+3*η/2)) := by
  obtain ⟨P,_,hP⟩ := recovery n
  have H := (hP η h θ).2.2.2 τ ⟨v,hv,he⟩
  have hs := (H _).mpr rfl
  exact ⟨_,⟨(fcSiteCoordinates_iff n θ _ _).mp hs.1,hs.2⟩,
    fun w hw => ((H w).mp ⟨(fcSiteCoordinates_iff n θ _ _).mpr hw.1,hw.2⟩).symm⟩

/-- Matrix consequences of the local comparison at the homogeneous
point. Every coefficient direction is lifted to square-zero matrices. -/
theorem homogeneous_jets (h : Flat.Regular n (2*cosh η)) :
    (pivots h).jets ∧
    ∀ v : Word n → ℂ, ∀ w : Index n → ℂ, v ≠ 0 →
      (∀ j, Step65.Det.EvalAt η v (fun p => p.w j) (w j)) →
      site n (cosh η) w = X^(2*n) →
      (pivots h).representation (Step65.Det.quotientMatrix (cosh η) w).det ≠ 0 :=
  ⟨(pivots h).site_jets,fun _ _ => (pivots h).quotient_nonzero (pivots h).site_jets⟩

end XXZ.Paper93B.GA

