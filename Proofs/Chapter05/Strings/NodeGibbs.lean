import StringsIX.OppResult
import StringsIX.OppBulk
import StringsIX.CoreSelected
import StringsIX.CompactIXCited

/-! The opposite-shift term in the probability limit is calculated
from the local response. All three choices of the boundary use the
same scalar. No exclusion of resonant lengths is needed. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Filter Matrix Finset Product Selection Bond
open scoped Topology
set_option maxHeartbeats 1600000
variable {c : Model}

open Prob
variable {m : ℕ → ℕ} [∀ L, Nonempty (Sector L (m L))]
  {V : ∀ L, Frame L (m L)}
  {f : Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {b z ν : ℝ} {U : ℂ}



open Step61.Site.Fusion.Spin.MetricForm Step61.Site.Fusion.Spin.MetricForm.Line

theorem strip.interior (hs : c.strip) :
    Product.ScalarQuotient.Interior (c.s-1) (anisotropy c.t) := by
  rw [show c.s-1 = c.s-2+1 by have := c.two_le; omega]
  exact Product.Recovery.interior_nonzero hs.angle.positive

def strip.meanOpp (hs : c.strip) (b z : ℝ) : ℂ :=
  Opp.centre hs.interior (c.w/2) b (Real.cos c.t) z

theorem strip.control_derivative (hs : c.strip) (hu : uniformBulk b z (Real.cos c.t)) :
    c.smallPassDerivative b z (hs.meanOpp b z) := by
  have hg : Spin.scalar (c.s-1) (anisotropy c.t) (c.w/2) ≠ 0 := by
    have he := Spin.factor_pos (c.s-1) (η:=anisotropy c.t) (v:=c.w/2)
      (by simp [anisotropy]) (by rw [← c.x0]; exact c.x0_off)
    intro h₀
    simp [Spin.factor,h₀] at he
  obtain ⟨B,K,δ,hc⟩ := Opp.caps_exists c hs hs.interior b z (Real.cos c.t)
  obtain ⟨hd,C,he⟩ := Opp.uniform_centre hu hc hg
  exact Opp.pass_of_centre c hs _ hd C he

theorem strip.logarithmic_limit (hs : c.strip)
    (hr : ∀ L, Rellich (Sector L (m L)))
    (hf : ∀ L, Prescribed c.per L (m L) c.p c.s c.t c.b c.d (V L) (f L) (q L))
    (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z)
    (hU : uniformBulk b z (Real.cos c.t))
    (hn : ∀ L i, (c.withLength m L).poly (q L i) (c.w-Complex.I*c.t) ≠ 0) :
    Tendsto (fun x : Sigma (fun L => Sector L (m L)) => c.evaluated q x.1 x.2)
      (large (c.sectorLaw m V b)) (𝓝 (c.terminalMean b z (c.jSite-hs.meanOpp b z))) := by
  exact hs.probability hr hf hν hν' ht hz hU
    ((hs.control_derivative hU).common hs hν hν' ht hz) hn

open MeasureTheory in
theorem selected_logarithmic (hr : ∀ L, Rellich (Sector L (m L)))
    (hc : c.p.Coprime c.s) (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) :
    ∃ (V : ∀ L, Frame L (m L)) (f : Ends.Values m) (q : ∀ L, Coeff L (m L)),
      (∀ L, Prescribed c.per L (m L) c.p c.s c.t c.b c.d (V L) (f L) (q L)) ∧
      ∀ b : ℝ, ∃ z : ℝ, z ≤ 0 ∧ HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z ∧
        ((b = 0 ∨ uniformBulk b z (Real.cos c.t)) →
          ∀ μ : Measure ℂ, ∀ [NullSingletonClass μ], ∀ᵐ w ∂μ,
            ∀ hw : w.re ≠ 0, ∀ ht' : |w.im-Real.pi| < Real.pi/(c.s:ℝ),
            let u := c.onStrip w hw
            let hs : u.strip := ⟨hc,ht'⟩
            Tendsto (fun x : Sigma (fun L => Sector L (m L)) => u.evaluated q x.1 x.2)
              (large (u.sectorLaw m V b)) (𝓝 (u.terminalMean b z (u.jSite-hs.meanOpp b z)))) := by
  choose V f q h using fun L => prescribe (hr L) c.hn c.hs c.per c.p c.b c.d
  refine ⟨V,f,q,h,fun b => ?_⟩
  obtain ⟨z,⟨hz,hz'⟩,_⟩ := field_unique b (Real.cos c.t) hν hν'
  refine ⟨z,hz,hz',fun hu μ _ => ?_⟩
  have hU : uniformBulk b z (Real.cos c.t) := by
    rcases hu with rfl|hU
    · exact bulk_zero _ _
    exact hU
  have hp : ∀ᵐ w ∂μ, ∀ L i, (c.withLength m L).poly (q L i) (w-Complex.I*c.t) ≠ 0 := by
    refine ae_all_iff.mpr fun L => ae_all_iff.mpr fun i => ?_
    rw [← (c.withLength m L).polynomial_eq c.t (f L) (q L) i]
    exact ((h L).fixed c.hn).ae_shift μ i (-(Complex.I*c.t))
  filter_upwards [hp] with w hw h₀ he
  have hs : (c.onStrip w h₀).strip := ⟨hc,he⟩
  exact hs.logarithmic_limit hr h hν hν' ht hz' hU hw

#print axioms strip.logarithmic_limit
#print axioms selected_logarithmic
end XXZ.StringsIX.Resonance.Model
end
