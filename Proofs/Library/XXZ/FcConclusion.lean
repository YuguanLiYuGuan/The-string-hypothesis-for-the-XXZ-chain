import XXZ.FcRealization
import XXZ.FcCompareT
import XXZ.FcPivotCoeff
import XXZ.FcBlockMain

/-! The application to the saturated order of the open chain.
The site hypotheses and the transfer comparison for Q remain explicit. -/
noncomputable section
open Polynomial Filter
namespace XXZ.Step37
open Step33 FcWronskian

namespace SiteData
variable {n : ℕ} {η : ℝ} (H : SiteData n η)

/-- A point of the generic family is a site polynomial and one solution
of (F). This indexing makes the two recursions uniform in both. -/
def Solutions := {p : (Index n → ℂ) × (Index n → ℂ) //
    p.1 ∈ H.good ∧ mapCoeff n (Complex.cosh η) p.2 = p.1}

/-- Only the triangular comparison for Q in the transfer relation.
The second comparison for T follows from (F). -/
def qComparison : Prop :=
  ∀ j : Fin n, ∃ p : FcExpr ((Index n ⊕ FcParameter) ⊕ {k : Fin n // j < k}),
    ∀ a : H.Solutions, p.eval (Sum.elim (Sum.elim a.val.1 (H.tau a.val.1 a.val.2))
      (fun k => a.val.2 (.inl k.val))) =
        (fcQPivot (Real.exp η) j : ℂ) * a.val.2 (.inl j)

theorem recursions (hη : 0 < η) (h : H.qComparison) :
    FcRecursions η (fun p : H.Solutions => Sum.elim p.val.1 (H.tau p.val.1 p.val.2))
      (fun p => p.val.2) := by
  refine ⟨h, fun j => ⟨tExpr (Complex.cosh η) j, ?_⟩⟩
  intro a
  rw [tExpr_eval _ _ _ _ _ a.property.2]
  have hh := reduce_trunc (Complex.cosh η) n (remainderT j a.val.2) j
    (remainderT_high j a.val.2)
  rw [remainderT_at] at hh
  exact divided_pivot j hη _ _ _ hh (reduce_head _ n 1 _)

theorem fullRank (hη : 0 < η) (h : H.qComparison) : FullRank n := by
  obtain ⟨p,hp⟩ := fc_recover hη (H.recursions hη h)
  let B : SiteInputs n η := {
    toSiteData := H
    recover := p
    recovery := fun y hy w hw j => hp ⟨(y,w),hy,hw⟩ j }
  exact B.fullRank hη

theorem degree (hη : 0 < η) (h : H.qComparison) (hn : 2 ≤ n) :
    2 * Nat.centralBinom (n - 2) * (n ^ 2 + 6 * n - 12) ≤ M n :=
  degree_lower_fc2 n hn (H.fullRank hη h)

theorem blocks (hη : 0 < η) (h : H.qComparison) :
    ∃ u : ℚ, u ≠ 0 ∧ tracePoly n = C (u ^ 2) * ∏ b : Bool × Bool, symBlockPoly n b :=
  tracePoly_symmetry_factor_fc2 n (H.fullRank hη h)

theorem degree_blocks (hη : 0 < η) (h : H.qComparison) (hn : 2 ≤ n) :
    (2*n).choose n * (2*n)^2 ≤ 32 * ∑ b : Bool × Bool, (symBlockPoly n b).natDegree :=
  degree_symBlockPoly_fc2 n hn (H.fullRank hη h)

end SiteData
end XXZ.Step37

namespace XXZ.Arithmetic
open Step37 Step22 Step33 MeasureTheory
open scoped ENNReal

theorem JointBounds.of_sites
    (h : ∀ n, 2 ≤ n → ∃ η : ℝ, 0 < η ∧ ∃ H : SiteData n η, H.qComparison)
    (hr : ∀ n, 2 ≤ n → ∀ z ∈ (polyC (xxzPoly n)).roots, ‖z/2‖ ≤ coarseRadius)
    (hl : ∃ C : ℝ, ∀ᶠ n in atTop, Real.log ((xxzPoly n).leadingCoeff : ℝ) ≤
      C * dimR n * lengthR n * Real.log (2 * lengthR n)) : JointBounds := by
  refine ⟨?_,hr,hl⟩
  intro n hn
  obtain ⟨η,hη,H,hc⟩ := h n hn
  exact H.fullRank hη hc

theorem JointBounds.laws_blocks (d : JointBounds) (k : ℕ) :
    (d.laws k : Measure ℂ) =
      (M (k+2) : ℝ≥0∞)⁻¹ • ∑ b : Bool × Bool,
        rootSum ((symBlockPoly (k+2) b).map (algebraMap ℚ ℂ)).roots :=
  xxzPoly_symmetry_rootLaw_fc2 _ (by omega) (d.full _ (by omega))

end XXZ.Arithmetic
