import AnnalsGibbs.ClaudeTBARootsC
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Topology

/-!
The edge factors (eq:edge) of 02_spectrum.tex, 285–292, for periodic and open chains.

With u_j = w/2 + jη, 𝗌(v) = v (Δ = 1) or sin v (Δ > 1), 𝖼(v) = 1 or cos v, [1] = 𝗌(η), b_±(v) = 𝖼(v) - 2g_± 𝗌(v)/[1] and
B = b_- b_+,

  h_j^per = 𝔱^{-j} 𝗌(u_j)^L,   h_j^op = r_j 𝗌(2u_j) 𝗌(u_j)^{2L}/B(-u_j),   r_0 = 1, r_{j+1} = r_j B(u_j)/B(-u_j).

The factors in front of 𝗌(u_j)^{rL} do not depend on L and vanish only on a null set, so they do not contribute to the
normalized logarithms.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Lim
open Seg Axis

/-- An entire function that is not identically zero vanishes only on a null set of points x + iu. -/
theorem entire_ae {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h : ∃ w, F w ≠ 0) : ∀ᵐ p : ℝ × ℝ, F (wL p) ≠ 0 := by
  have h1 : AnalyticOnNhd ℂ F univ := fun w _ => hF.analyticAt w
  have h2 : ∀ᶠ w in codiscreteWithin (univ : Set ℂ), F w ≠ 0 := by
    rcases h1.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h3 | h3
    · obtain ⟨w, hw⟩ := h
      exact absurd (h3 (mem_univ w)) hw
    · exact h3
  have h3 : ∀ᵐ w : ℂ, F w ≠ 0 := by
    have h4 := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℂ)) MeasurableSet.univ h2
    rwa [Measure.restrict_univ] at h4
  have h5 := (Complex.volume_preserving_equiv_real_prod.symm).quasiMeasurePreserving.ae h3
  filter_upwards [h5] with p hp
  have e : Complex.measurableEquivRealProd.symm p = wL p := by
    unfold wL
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
  rwa [e] at hp

/-- Edge factors independent of the length, nonzero almost everywhere, satisfy the condition of the theorems. -/
theorem edge_ae {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {c : ℕ → ℂ → ℂ} (h : ∀ l, ∀ᵐ p : ℝ × ℝ, c l (wL p) ≠ 0) (l : ℕ) :
    ∀ᵐ p : ℝ × ℝ, (∀ _ : ℕ, c l (wL p) ≠ 0) ∧ Tendsto (fun L => lg (N L) (c l (wL p))) atTop (𝓝 0) := by
  filter_upwards [h l] with p hp using ⟨fun _ => hp, edge_fixed hN _⟩

section Ends
variable (s c : ℂ → ℂ) (η : ℂ) (gm gp : ℝ)

/-- b(v) = 𝖼(v) - 2g 𝗌(v)/[1], (eq:tau). -/
def bEnd (g : ℝ) (v : ℂ) : ℂ := c v - 2 * g * s v / s η

/-- B = b_- b_+. -/
def BEnd (v : ℂ) : ℂ := bEnd s c η gm v * bEnd s c η gp v

/-- r_0 = 1, r_{j+1} = r_j B(u_j)/B(-u_j), u_j = w/2 + jη. -/
def rEnd (j : ℕ) (w : ℂ) : ℂ := ∏ l ∈ Finset.range j, BEnd s c η gm gp (w/2 + l*η) / BEnd s c η gm gp (-(w/2 + l*η))

theorem rEnd_zero (w : ℂ) : rEnd s c η gm gp 0 w = 1 := by simp [rEnd]

theorem rEnd_succ (j : ℕ) (w : ℂ) : rEnd s c η gm gp (j+1) w =
    rEnd s c η gm gp j w * (BEnd s c η gm gp (w/2 + j*η) / BEnd s c η gm gp (-(w/2 + j*η))) := by
  unfold rEnd; rw [Finset.prod_range_succ]

/-- r_j 𝗌(2u_j)/B(-u_j). -/
def cOpen (j : ℕ) (w : ℂ) : ℂ := rEnd s c η gm gp j w * s (2*(w/2 + j*η)) / BEnd s c η gm gp (-(w/2 + j*η))

variable {s c}

theorem BEnd_diff (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) : Differentiable ℂ (BEnd s c η gm gp) := by
  unfold BEnd bEnd; fun_prop

theorem BEnd_ae (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (hs0 : s 0 = 0) (hc0 : c 0 ≠ 0) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    ∀ᵐ p : ℝ × ℝ, BEnd s c η gm gp (a * wL p + b) ≠ 0 := by
  refine entire_ae (F := fun w => BEnd s c η gm gp (a * w + b)) ((BEnd_diff η gm gp hs hc).comp (by fun_prop)) ⟨-b/a, ?_⟩
  have e : a * (-b/a) + b = 0 := by field_simp; ring
  rw [e]
  unfold BEnd bEnd
  rw [hs0]
  simp [hc0]

/-- The open edge factors vanish or have a pole only on a null set. -/
theorem cOpen_ae (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (hs0 : s 0 = 0) (hc0 : c 0 ≠ 0) (hs1 : ∃ v, s v ≠ 0) (j : ℕ) :
    ∀ᵐ p : ℝ × ℝ, cOpen s c η gm gp j (wL p) ≠ 0 := by
  have h1 : ∀ᵐ p : ℝ × ℝ, ∀ l : ℕ, BEnd s c η gm gp (wL p/2 + l*η) ≠ 0 := ae_all_iff.2 fun l => by
    filter_upwards [BEnd_ae η gm gp hs hc hs0 hc0 (a := 1/2) (by norm_num) (l*η)] with p hp
    rwa [show wL p/2 + l*η = 1/2 * wL p + l*η by ring]
  have h2 : ∀ᵐ p : ℝ × ℝ, ∀ l : ℕ, BEnd s c η gm gp (-(wL p/2 + l*η)) ≠ 0 := ae_all_iff.2 fun l => by
    filter_upwards [BEnd_ae η gm gp hs hc hs0 hc0 (a := -(1/2)) (by norm_num) (-(l*η))] with p hp
    rwa [show -(wL p/2 + l*η) = -(1/2) * wL p + -(l*η) by ring]
  have h3 : ∀ᵐ p : ℝ × ℝ, s (2*(wL p/2 + j*η)) ≠ 0 := by
    obtain ⟨v, hv⟩ := hs1
    refine entire_ae (F := fun w => s (2*(w/2 + j*η))) (hs.comp (by fun_prop)) ⟨v - 2*j*η, ?_⟩
    rwa [show 2*((v - 2*j*η)/2 + j*η) = v by ring]
  filter_upwards [h1, h2, h3] with p a1 a2 a3
  unfold cOpen rEnd
  exact div_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun l _ => div_ne_zero (a1 l) (a2 l)) a3) (a2 j)

end Ends

/-- The periodic edge factors h_j^per = 𝔱^{-j} 𝗌(u_j)^L at u_j = w/2 + jη. -/
def hPer (s : ℂ → ℂ) (η tw : ℂ) (L j : ℕ) (w : ℂ) : ℂ := (tw ^ j)⁻¹ * s (w/2 + j*η) ^ L

/-- The open edge factors h_j^op = r_j 𝗌(2u_j) 𝗌(u_j)^{2L}/B(-u_j). -/
def hOpen (s c : ℂ → ℂ) (η : ℂ) (gm gp : ℝ) (L j : ℕ) (w : ℂ) : ℂ :=
  rEnd s c η gm gp j w * (s (2*(w/2 + j*η)) * s (w/2 + j*η) ^ (2*L)) / BEnd s c η gm gp (-(w/2 + j*η))

theorem hOpen_eq (s c : ℂ → ℂ) (η : ℂ) (gm gp : ℝ) (L j : ℕ) (w : ℂ) :
    hOpen s c η gm gp L j w = cOpen s c η gm gp j w * s (w/2 + j*η) ^ (2*L) := by
  unfold hOpen cOpen; ring

#print axioms cOpen_ae
#print axioms edge_ae

end XXZ.AnnalsGibbs.TBA.Lim
