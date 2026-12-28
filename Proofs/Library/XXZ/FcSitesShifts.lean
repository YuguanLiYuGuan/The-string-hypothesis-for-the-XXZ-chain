import XXZ.FcSitesRoots
import Mathlib.Analysis.Complex.SqrtDeriv

/-! Choosing a shift for each site root, including the homogeneous site.
The explicit choice of branches is only required to be continuous at zero. -/

noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Step37
open FcWronskian

/-- A right inverse to θ ↦ sinh² θ. -/
def fcShift (z : ℂ) : ℂ :=
  Complex.log ((1+z).sqrt + z.sqrt)

theorem fcShift_zero : fcShift 0 = 0 := by simp [fcShift]

theorem fcShift_spec (z : ℂ) : Complex.sinh (fcShift z) ^ 2 = z := by
  have sq (w : ℂ) : w.sqrt ^ 2 = w := Complex.cpow_ofNat_inv_pow w 2
  have he : ((1+z).sqrt + z.sqrt) * ((1+z).sqrt - z.sqrt) = 1 := by
    rw [← sq_sub_sq, sq, sq, add_sub_cancel_right]
  have hn := left_ne_zero_of_mul_eq_one he
  rw [fcShift, Complex.sinh, Complex.exp_neg, Complex.exp_log hn, (mul_eq_one_iff_inv_eq₀ hn).mp he]
  convert sq z using 2
  ring

theorem fcShift_tendsto : Tendsto fcShift (𝓝 0) (𝓝 0) := by
  have hs : ContinuousAt Complex.sqrt 0 := Complex.continuousAt_sqrt (by simp)
  have ht : ContinuousAt (fun z : ℂ => (1+z).sqrt) 0 :=
    (Complex.continuousAt_sqrt (z := (1:ℂ) + 0) (by simp)).comp
      (continuousAt_const.add continuousAt_id)
  have h : ContinuousAt fcShift 0 := (ht.add hs).clog (by simp)
  simpa only [fcShift_zero] using h.tendsto

/-- Every root of the site polynomial is assigned one complex shift. -/
def fcSiteShifts (n : ℕ) (y : Index n → ℂ) (j : Fin (2*n)) : ℂ :=
  fcShift (fcSiteRoots n y j)

theorem fcSiteShifts_prod (n : ℕ) (y : Index n → ℂ) :
    (∏ j, (X - C (Complex.sinh (fcSiteShifts n y j) ^ 2))) = fcSitePolynomial n y := by
  simp only [fcSiteShifts, fcShift_spec, fcSiteRoots_prod]

theorem fcSiteShifts_tendsto (n : ℕ) : Tendsto (fcSiteShifts n) (𝓝 0) (𝓝 0) :=
  tendsto_pi_nhds.mpr fun i => fcShift_tendsto.comp (tendsto_pi_nhds.mp (fcSiteRoots_tendsto n) i)

theorem fcSiteShifts_zero (n : ℕ) : fcSiteShifts n 0 = 0 :=
  tendsto_nhds_unique (tendsto_pure_nhds _ _) ((fcSiteShifts_tendsto n).mono_left (pure_le_nhds _))

end XXZ.Step37
