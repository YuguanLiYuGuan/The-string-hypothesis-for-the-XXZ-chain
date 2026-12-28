import XXZ.FcFiniteFamily
import XXZ.FcCompareQ

/-! The free-end scalar transfer relation determines the descending
comparison for Q. The simultaneous physical realization of this scalar
relation and (F) at generic sites is still required. -/
noncomputable section
open Polynomial Filter
namespace XXZ.Step37.SiteData
open FcWronskian
variable {n : ℕ} {η : ℝ} (H : SiteData n η)

/-- The transfer values in the common eigenvector equation of SiteData
satisfy the scalar transfer identity, without dividing by Q. -/
def transferIdentity : Prop :=
  ∀ a : H.Solutions, ∀ u : FcParameter,
    H.tau a.val.1 a.val.2 u * betheDenominator n a.val.2 η u.val =
      betheNumerator n a.val.2 η u.val

theorem comparison_of_transfer (hη : 0 < η) (ht : H.transferIdentity) :
    H.qComparison :=
  transfer_compare hη (x := fun a : H.Solutions => a.val.2)
    (y := fun a => a.val.1) (fun a => a.property.2) H.tau_span ht

theorem fullRank_of_transfer (hη : 0 < η) (ht : H.transferIdentity) :
    FullRank n := H.fullRank hη (H.comparison_of_transfer hη ht)

theorem degree_of_transfer (hη : 0 < η) (ht : H.transferIdentity) (hn : 2 ≤ n) :
    (2*n).choose n * (2*n)^2 ≤ 32 * M n :=
  degree_lower_thirty_two_fc2 n hn (H.fullRank_of_transfer hη ht)

theorem blocks_of_transfer (hη : 0 < η) (ht : H.transferIdentity) :
    (∃ u : ℚ, u ≠ 0 ∧ tracePoly n = C (u^2) * ∏ b : Bool × Bool, symBlockPoly n b) ∧
    M n = ∑ b : Bool × Bool, (symBlockPoly n b).natDegree :=
  ⟨tracePoly_symmetry_factor_fc2 n (H.fullRank_of_transfer hη ht),
    M_eq_symBlockPoly_fc2 n (H.fullRank_of_transfer hη ht)⟩

end XXZ.Step37.SiteData

namespace XXZ.Arithmetic
open Step37 Step22 Step33 MeasureTheory
open scoped ENNReal

theorem JointBounds.of_transfer
    (h : ∀ n, 2 ≤ n → ∃ η : ℝ, 0 < η ∧ ∃ H : SiteData n η, H.transferIdentity)
    (hr : ∀ n, 2 ≤ n → ∀ z ∈ (polyC (xxzPoly n)).roots, ‖z/2‖ ≤ coarseRadius)
    (hl : ∃ C : ℝ, ∀ᶠ n in atTop, Real.log ((xxzPoly n).leadingCoeff : ℝ) ≤
      C * dimR n * lengthR n * Real.log (2 * lengthR n)) : JointBounds := by
  refine JointBounds.of_sites ?_ hr hl
  intro n hn
  obtain ⟨η,hη,H,ht⟩ := h n hn
  exact ⟨η,hη,H,H.comparison_of_transfer hη ht⟩

theorem rootLaw_of_transfer {n : ℕ} {η : ℝ} (H : SiteData n η)
    (hη : 0 < η) (ht : H.transferIdentity) (hn : 2 ≤ n) :
    (rootLaw (xxzPoly n)
      (paperPoly_pos hn (coeffCommute_all n) (H.fullRank_of_transfer hη ht)) : Measure ℂ) =
      (M n : ℝ≥0∞)⁻¹ •
      ∑ b : Bool × Bool, rootSum ((symBlockPoly n b).map (algebraMap ℚ ℂ)).roots :=
  xxzPoly_symmetry_rootLaw_fc2 n hn (H.fullRank_of_transfer hη ht)

end XXZ.Arithmetic
