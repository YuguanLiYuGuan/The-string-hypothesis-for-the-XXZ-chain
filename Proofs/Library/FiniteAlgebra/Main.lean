import XXZ.FcComplete
import XXZ.FcConclusion
import XXZ.PhaseThreeLink

/-! Consequences of the joint dimension for the free-end half-filled chain.
Lengths start at four when dividing by the degree. -/
noncomputable section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal
namespace XXZ.Step37

theorem joint_dimension (n : ℕ) :
    Module.finrank (RatFunc ℚ) (jointAlgebra n) = (2*n).choose n :=
  fullRank_all n

theorem degree_all (n : ℕ) (hn : 2 ≤ n) :
    2 * Nat.centralBinom (n-2) * (n^2+6*n-12) ≤ M n :=
  degree_lower_fc2 n hn (fullRank_all n)

theorem degree_thirty_two_all (n : ℕ) (hn : 2 ≤ n) :
    (2*n).choose n * (2*n)^2 ≤ 32 * M n :=
  degree_lower_thirty_two_fc2 n hn (fullRank_all n)

theorem trace_symmetry_all (n : ℕ) :
    ∃ u : ℚ, u ≠ 0 ∧ tracePoly n = C (u ^ 2) * ∏ b : Bool × Bool, symBlockPoly n b :=
  tracePoly_symmetry_factor_fc2 n (fullRank_all n)

theorem degree_sum_all (n : ℕ) :
    M n = ∑ b : Bool × Bool, (symBlockPoly n b).natDegree :=
  M_eq_symBlockPoly_fc2 n (fullRank_all n)

theorem degree_blocks_all (n : ℕ) (hn : 2 ≤ n) :
    (2*n).choose n * (2*n)^2 ≤ 32 * ∑ b : Bool × Bool, (symBlockPoly n b).natDegree :=
  degree_symBlockPoly_fc2 n hn (fullRank_all n)

end XXZ.Step37

namespace XXZ.Arithmetic
open Step37 Step22 Step33 Step61.Fixed

theorem xxzPoly_factor_all (n : ℕ) :
    ∃ u : ℚ, u ≠ 0 ∧ (xxzPoly n).map (Int.castRingHom ℚ) =
      C u * ∏ b : Bool × Bool, symBlockPoly n b :=
  xxzPoly_symmetry_factor_fc2 n (fullRank_all n)

theorem xxzPoly_roots_all (n : ℕ) :
    (polyC (xxzPoly n)).roots = (Finset.univ : Finset (Bool × Bool)).val.bind
      fun b => ((symBlockPoly n b).map (algebraMap ℚ ℂ)).roots :=
  xxzPoly_symmetry_roots_fc2 n (fullRank_all n)

theorem xxzPoly_pos {n : ℕ} (hn : 2 ≤ n) : 0 < (xxzPoly n).natDegree :=
  paperPoly_pos hn (coeffCommute_all n) (fullRank_all n)

def jointLaw (k : ℕ) : ProbabilityMeasure ℂ :=
  rootLaw (xxzPoly (k+2)) (xxzPoly_pos (by omega))

theorem jointLaw_blocks (k : ℕ) :
    (jointLaw k : Measure ℂ) =
      (M (k+2) : ℝ≥0∞)⁻¹ • ∑ b : Bool × Bool,
        rootSum ((symBlockPoly (k+2) b).map (algebraMap ℚ ℂ)).roots :=
  xxzPoly_symmetry_rootLaw_fc2 _ (by omega) (fullRank_all _)

def RadiusBound : Prop :=
  ∀ n, 2 ≤ n → ∀ z ∈ (polyC (xxzPoly n)).roots, ‖z/2‖ ≤ coarseRadius

def LeadingBound : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, Real.log ((xxzPoly n).leadingCoeff : ℝ) ≤
    C * dimR n * lengthR n * Real.log (2 * lengthR n)

theorem JointBounds.of_radius_leading (hr : RadiusBound) (hl : LeadingBound) :
    JointBounds :=
  ⟨fun n _ => fullRank_all n,hr,hl⟩

theorem jointLaw_limit (hr : RadiusBound) (hl : LeadingBound)
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {μ : ProbabilityMeasure ℂ} (hw : Tendsto (jointLaw ∘ j) atTop (𝓝 μ)) :
    JointLimit (fun k => j k + 2) μ :=
  (JointBounds.of_radius_leading hr hl).limit hj hw

theorem jointLaw_away (hr : RadiusBound) (hl : LeadingBound)
    (hs : ∀ (j : ℕ → ℕ), Tendsto j atTop atTop → ∀ μ : ProbabilityMeasure ℂ,
      Tendsto (jointLaw ∘ j) atTop (𝓝 μ) → ∀ᵐ z ∂(μ : Measure ℂ), z ∈ S₀)
    {C : ℝ} (hC : 0 < C)
    (hupper : ∀ᶠ n in atTop, (M n : ℝ) ≤ C * dimR n * lengthR n ^ 2)
    (hL : OrderLeadingBound)
    (hk : ∀ᶠ n : ℕ in atTop, RankAtOne n)
    (ht : ∀ᶠ n : ℕ in atTop, CompressedTail n) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ᶠ k in atTop,
      c ≤ (jointLaw k : Measure ℂ).real {z | ε < |z.im|} :=
  (JointBounds.of_radius_leading hr hl).away_of_order hs hC hupper hL hk ht

end XXZ.Arithmetic
