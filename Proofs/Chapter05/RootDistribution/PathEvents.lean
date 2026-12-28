import Original56.PathFrames
import AnnalsGibbs.ClaudeTBAOrdE

/-!
The quadratic equation of ξ and the limits of A_ij, B_ij, C_ij as events at one point, their independence of the signs of
h_l and Q_l, and the two gaps at b = z = 0 (09_segments.tex:102-106, 121-129).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original.Sel
open Bridge Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Frame Coeff Fixed)
open Gibbs.Bond (pressure)
open XXZ.StringsIX (Prob.Weights Prob.large)
open XXZ.StringsIX.Resonance.Opp
open XXZ.StringsIX.Resonance.Model (BergamaschiChen linkTemperature linkTemperature_pos)
open XXZ.StringsIX.Segment.Plane (Schedule Index spectral)
open Step61.Site.Fusion.Spin.MetricForm
open Product.ScalarQuotient (Interior)

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩


/-- [A_ij]_L is within ε of a, and [B_ij]_L within ε of b. -/
def PairAt (N : ℝ) (h Q : ℕ → ℂ) (i j : ℕ) (a b ε : ℝ) : Prop :=
  (Fu h Q i j ≠ 0 ∧ |lg N (Fu h Q i j) - a| < ε) ∧ (Fu h Q (i+1) (j+1) ≠ 0 ∧ |lg N (Fu h Q (i+1) (j+1)) - b| < ε)

/-- [C_ij]_L and [B_ik]_L + [A_kj]_L - x are within ε of c. -/
def ChildAt (N : ℝ) (h Q : ℕ → ℂ) (i k j : ℕ) (x c ε : ℝ) : Prop :=
  Fu h Q (i+1) j ≠ 0 ∧ |lg N (Fu h Q (i+1) j) - c| < ε ∧ |lg N (Fu h Q (i+1) (k+1)) + lg N (Fu h Q k j) - x - c| < ε

/-- |ξ| + |a_L| + |a_R| ≤ B, and the denominators B_ik, A_kj, h_i, h_j of ξ, a_L, a_R are not zero. -/
def SmallAt (h Q : ℕ → ℂ) (i k j : ℕ) (B : ℝ) : Prop :=
  Fu h Q (i+1) (k+1) ≠ 0 ∧ Fu h Q k j ≠ 0 ∧ h i ≠ 0 ∧ h j ≠ 0 ∧ ‖Seg.xi h Q i k j‖ + ‖Seg.aL h Q i k j‖ + ‖Seg.aR h Q i k j‖ ≤ B

/-- 09_segments.tex:102-106: the quadratic equation of ξ, and ξ is near one of the roots 0, 1. -/
def RootsAt (h Q : ℕ → ℂ) (i k j : ℕ) (δ : ℝ) : Prop :=
  (Seg.p h Q i k * (1 - Seg.xi h Q i k j) - 1) * (Seg.p h Q k j * (1 - Seg.xi h Q i k j) - 1) =
      Seg.p h Q i j * Seg.xi h Q i k j ∧
    (‖Seg.xi h Q i k j‖ ≤ 8 * δ ^ 2 ∨ ‖1 - Seg.xi h Q i k j‖ ≤ 8 * δ)

section Scale
variable (h Q : ℕ → ℂ) {c ς : ℂ}

theorem ne_of_sq (hc : c * c = 1) : c ≠ 0 := fun h0 => by rw [h0, zero_mul] at hc; exact zero_ne_one hc

theorem Fu_cs (hς : ς * ς = 1) (i j : ℕ) : Fu (fun l => c * h l) (fun l => ς * Q l) i j = c * Fu h Q i j := by
  rw [Fu_sign _ _ hς, Fu_mul]

theorem p_cs (hc : c * c = 1) (hς : ς * ς = 1) (i j : ℕ) :
    Seg.p (fun l => c * h l) (fun l => ς * Q l) i j = Seg.p h Q i j := by
  have e : c * Fu h Q i j * (c * Fu h Q (i+1) (j+1)) / (c * h i * (c * h j)) =
      Fu h Q i j * Fu h Q (i+1) (j+1) / (h i * h j) := by
    rw [mul_mul_mul_comm, mul_mul_mul_comm c (h i), mul_div_mul_left _ _ (mul_ne_zero (ne_of_sq hc) (ne_of_sq hc))]
  exact (congrArg₂ (fun x y => x * y / (c * h i * (c * h j))) (Fu_cs h Q (c := c) hς i j)
    (Fu_cs h Q (c := c) hς (i+1) (j+1))).trans e

theorem xi_cs (hc : c * c = 1) (hς : ς * ς = 1) (i k j : ℕ) :
    Seg.xi (fun l => c * h l) (fun l => ς * Q l) i k j = Seg.xi h Q i k j := (XiP.xi_hom h Q (ne_of_sq hc) hς i k j).1

theorem lg_cs (hc : c * c = 1) (N : ℝ) (U : ℂ) : lg N (c * U) = lg N U := by
  have h1 : ‖c‖ * ‖c‖ = 1 := by rw [← norm_mul, hc, norm_one]
  have h2 : ‖c‖ = 1 := (mul_self_eq_one_iff.1 h1).resolve_right fun h3 => by linarith [norm_nonneg c]
  unfold lg
  rw [norm_mul, h2, one_mul]

variable {h Q}

theorem near_cs (hc : c * c = 1) (hς : ς * ς = 1) {i j : ℕ} {B : ℝ}
    (H : ‖Seg.p (fun l => c * h l) (fun l => ς * Q l) i j - 1‖ ≤ B) : ‖Seg.p h Q i j - 1‖ ≤ B := by
  rwa [p_cs h Q hc hς] at H

theorem smallAt_cs (hc : c * c = 1) (hς : ς * ς = 1) {i k j : ℕ} {B : ℝ}
    (H : SmallAt (fun l => c * h l) (fun l => ς * Q l) i k j B) : SmallAt h Q i k j B := by
  obtain ⟨h1, h2, h4, h5, h3⟩ := H
  obtain ⟨e1, e2, e3⟩ := XiP.xi_hom h Q (ne_of_sq hc) hς i k j
  rw [Fu_cs h Q hς] at h1 h2
  rw [e1, e2, e3] at h3
  exact ⟨right_ne_zero_of_mul h1, right_ne_zero_of_mul h2, right_ne_zero_of_mul h4, right_ne_zero_of_mul h5, h3⟩

theorem rootsAt_cs (hc : c * c = 1) (hς : ς * ς = 1) {i k j : ℕ} {δ : ℝ}
    (H : RootsAt (fun l => c * h l) (fun l => ς * Q l) i k j δ) : RootsAt h Q i k j δ := by
  unfold RootsAt at H ⊢
  rwa [xi_cs h Q hc hς, p_cs h Q hc hς, p_cs h Q hc hς, p_cs h Q hc hς] at H

theorem pairAt_cs (hc : c * c = 1) (hς : ς * ς = 1) {N x y ε : ℝ} {i j : ℕ}
    (H : PairAt N (fun l => c * h l) (fun l => ς * Q l) i j x y ε) : PairAt N h Q i j x y ε := by
  unfold PairAt at H ⊢
  rw [Fu_cs h Q hς, Fu_cs h Q hς, lg_cs hc, lg_cs hc] at H
  exact ⟨⟨right_ne_zero_of_mul H.1.1, H.1.2⟩, right_ne_zero_of_mul H.2.1, H.2.2⟩

theorem childAt_cs (hc : c * c = 1) (hς : ς * ς = 1) {N x y ε : ℝ} {i k j : ℕ}
    (H : ChildAt N (fun l => c * h l) (fun l => ς * Q l) i k j x y ε) : ChildAt N h Q i k j x y ε := by
  unfold ChildAt at H ⊢
  rw [Fu_cs h Q hς, Fu_cs h Q hς, Fu_cs h Q hς, lg_cs hc, lg_cs hc, lg_cs hc] at H
  exact ⟨right_ne_zero_of_mul H.1, H.2⟩

theorem xiLim_cs (hc : c * c = 1) (hς : ς * ς = 1) {N x ε : ℝ} {i k j : ℕ}
    (H : Seg.xi (fun l => c * h l) (fun l => ς * Q l) i k j ≠ 0 ∧
      |lg N (Seg.xi (fun l => c * h l) (fun l => ς * Q l) i k j) - x| < ε) :
    Seg.xi h Q i k j ≠ 0 ∧ |lg N (Seg.xi h Q i k j) - x| < ε := by
  rwa [xi_cs h Q hc hς] at H

end Scale

/-- The two roots, 09_segments.tex:102-106. -/
theorem roots_of_near {h Q : ℕ → ℂ} {i k j : ℕ} {δ : ℝ} (hik : i < k) (hkj : k < j) (h1 : ‖Seg.p h Q i k - 1‖ ≤ δ)
    (h2 : ‖Seg.p h Q k j - 1‖ ≤ δ) (h3 : ‖Seg.p h Q i j - 1‖ ≤ δ) (hd : δ ≤ 1/2) : RootsAt h Q i k j δ := by
  have e := StringsIX.Segment.quadratic (q := Q) (h := h)
    (StringsIX.Segment.conditions_of_p hik hkj (StringsIX.Segment.p_near h1 hd) (StringsIX.Segment.p_near h2 hd))
  exact ⟨e, StringsIX.Segment.dichotomy e h1 h2 h3 hd⟩

theorem ratio_abs {N : ℝ} {u v : ℂ} {x y ε : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (h1 : |lg N u - x| < ε/2) (h2 : |lg N v - y| < ε/2) :
    |lg N (u / v) - (x - y)| < ε := by
  rw [Seg.lg_div hu hv]
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- 09_segments.tex:123-127: the limit of [A_ij/C_ij]_L at b = z = 0. -/
def gapA (H : ℕ → ℝ) (i k j : ℕ) : ℝ :=
  (1 - Seg.cD (j-i) - Seg.cD (k-i)) * (H i - H k) + (Seg.cD (j-i) - Seg.cD (j-k)) * (H j - H k)

/-- The reflected expression, the limit of [B_ij/C_ij]_L at b = z = 0. -/
def gapB (H : ℕ → ℝ) (i k j : ℕ) : ℝ :=
  (1 - Seg.cD (j-i) - Seg.cD (j-k)) * (H j - H k) + (Seg.cD (j-i) - Seg.cD (k-i)) * (H i - H k)

theorem gap_eq (H : ℕ → ℝ) (i k j : ℕ) :
    H i + Seg.cD (j-i) * (H j - H i) - cE H (fun x y => Seg.cD (y-x) * (H y - H x)) i k j = gapA H i k j ∧
    H j - Seg.cD (j-i) * (H j - H i) - cE H (fun x y => Seg.cD (y-x) * (H y - H x)) i k j = gapB H i k j := by
  unfold gapA gapB cE
  constructor <;> ring

theorem gap_pos {H : ℕ → ℝ} {i k j : ℕ} (hs : StrictSeg H i j) (hk : MaxAt H i k j) :
    0 < gapA H i k j ∧ 0 < gapB H i k j := by
  have s := Seg.start_lt (I := fun x y => Seg.cD (y-x) * (H y - H x)) hs hk rfl rfl rfl
  have s1 : cE H (fun x y => Seg.cD (y-x) * (H y - H x)) i k j < H i + Seg.cD (j-i) * (H j - H i) := s.1
  have s2 : cE H (fun x y => Seg.cD (y-x) * (H y - H x)) i k j < H j - Seg.cD (j-i) * (H j - H i) := s.2
  constructor
  · rw [← (gap_eq H i k j).1]; linarith
  · rw [← (gap_eq H i k j).2]; linarith

end XXZ.AnnalsGibbs.TBA.Original.Sel
end
