import AFOSixStrongR
import AFOSixStrongC

/-! Theorem 6.3(1) for the Gibbs law conditioned on the sector, Δ ≥ 1.
Here the roots are given by the specified Baxter polynomials. -/
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps.AF
open Lim Seg Inv Asg Six
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed)
open Gibbs.Bond (pressure)
open Trunc (psiRow)

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {a g b z ν : ℝ}


/-! ### Δ = 1 -/

section Isotropic
variable {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
include hl

variable [∀ L, Nonempty (Sector L (m L))] (hF : ∀ L, FixedZ per L (m L) 0 1 a g (V L) (f L) (q L)) (hm : ∀ L, m L ≤ L)
  (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
  (hν : 0 < ν) (hν' : ν ≤ 1/2) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b 1) (ν-1/2) z)
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → OnePoint ℂ}
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly id (fun _ => 1) (q L i) (ends per a g) w = C * Qline (r L i) w)

local notation "ℙ" => gibbsD 1 per a g V b

include hF hm hT hν hν' hn hz hr in
theorem strong_isotropic {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) :
    ∃ S : ∀ L (_ : Sector L (m L)), Strings (fun j : ℕ => j) ℝ ((ends per a g).r * m L),
      Strong ℙ (ends per a g).r volume (fun j : ℕ => j) (axisH 1)
        (fun j x => T z b j x - holes (l z b) (T z b) j x) (halfR (ends per a g))
        (fun L ω i => posR (r L ω i))
        (fun L ω j => Six.Pos (psiRow ((ends per a g).h id (fun _ => 1) Complex.I L)
          (fusedT (ends per a g) id (fun _ => 1) 1 L (f L ω)) 1 j)) h S := by
  exact Six.AF.strong_isotropic (b := b) (z := z) ℙ hl hT
    (ends per a g) (ends_unit per a g) r (conj_isotropic hF hr) (num hn _ _) (hol_isotropic hF hr)
    (fun _ hD => sec_isotropic hF hm hl hT hν (by linarith) hn hz hD)
    (Original.prob_isotropic hl hT hF hr hm hν hν' hn hz) hh hh'
end Isotropic

/-! ### Δ > 1 -/

section EasyAxis
variable {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
include hΔ hl

variable [∀ L, Nonempty (Sector L (m L))] (hF : ∀ L, FixedZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L) (q L))
  (hm : ∀ L, m L ≤ L) (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
  (hν : 0 < ν) (hν' : ν ≤ 1/2) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sin Complex.cos (q L i) (ends per a g) w = C * Qcirc (r L i) w)

local notation "ℙ" => gibbsD Δ per a g V b

include hF hm hT hν hν' hn hz hr in
theorem strong_easyAxis {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) :
    ∃ S : ∀ L (_ : Sector L (m L)), Strings (fun j : ℕ => j) Circ ((ends per a g).r * m L),
      Strong ℙ (ends per a g).r volume (fun j : ℕ => j) (axisH (Real.arcosh Δ))
        (fun j x => T z b j x - holes (l z b) (T z b) j x) (halfC (ends per a g))
        (fun L ω i => posC (r L ω i))
        (fun L ω j => PosC (psiRow ((ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L)
          (fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f L ω)) (Real.arcosh Δ) j)) h S := by
  exact Six.AF.strong_easyAxis (b := b) (z := z) ℙ hΔ hl hT (ends per a g) (ends_unit per a g) r (conj_easyAxis hF hr) (num hn _ _) (hol_easyAxis hF hr)
    (fun _ hD => sec_easyAxis hF hΔ hm hl hT hν (by linarith) hn hz hD)
    (Original.prob_easyAxis hΔ hl hT hF hr hm hν hν' hn hz) hh hh'
end EasyAxis

#print axioms Steps.AF.strong_isotropic
#print axioms Steps.AF.strong_easyAxis
end XXZ.AnnalsGibbs.TBA.Bridge.Steps.AF
end
