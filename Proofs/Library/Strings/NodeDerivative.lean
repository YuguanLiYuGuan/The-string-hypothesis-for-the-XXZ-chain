import StringsIX.NodeSampler
import StringsIX.NodeDenIXMean

/-! Resonance estimate. Under the same bulk hypothesis as the
non-resonant statement, it suffices to control the antisymmetric
spectral derivative at ordinary boundaries and at the free ends.
The frames at different nodes need not be related. -/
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

variable {V' : ∀ L, Frame L (m L)} {f' : Ends.Values m} {q' : ∀ L, Coeff L (m L)}

def oppositeMean (d : Model) (m : ℕ → ℕ) [∀ L, Nonempty (Sector L (m L))] (b : ℝ) (D : ℂ) :=
  ∀ (W : ∀ L, Frame L (m L)) (g : Ends.Values m) (r : ∀ L, Coeff L (m L)),
    (∀ L, Fixed d.per L (m L) d.t d.b d.d (W L) (g L) (r L)) →
      Vanishing (d.sectorLaw m W b) (fun L i =>
        deriv ((d.withLength m L).oppositeP (g L i)) 0 / (d.multiplicity*(L:ℂ)) - D)

theorem strip.differentiated (hs : c.strip)
    (hr : ∀ L, Rellich (Sector L (m L)))
    (h : ∀ L, Fixed c.per L (m L) c.t c.b c.d (V L) (f L) (q L))
    (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z)
    (hU : uniformBulk b z (Real.cos c.t))
    (hsum : c.mu false b z (Real.cos c.t) + c.mu true b z (Real.cos c.t) = c.jSite - U)
    (hu : ∃ᶠ x in 𝓝[≠] c.b, (c.setB x).oppositeMean m b (c.jSite-U)) :
    Vanishing (c.sectorLaw m V b) (fun L i => c.scaledD m V L i -
      (-(c.withLength m L).dM_b)*c.terminalMean b z U) := by
  refine c.sampled (m:=m) (V:=V) (b:=b) (T:=c.terminalMean b z U) (S:={x | (c.setB x).oppositeMean m b (c.jSite-U)}) hu ?_
  intro x hx _
  let d := c.setB x
  have hu' : d.oppositeMean m b (c.jSite-U) := hx
  have hy : d.strip := hs
  choose W g r hr' using fun L => select_angle (hr L) d.hn d.per d.b d.d
  have ha : ∀ L, Fixed d.per L (m L) d.t d.b d.d (W L) (g L) (r L) :=
    fun L => (hr' L).fixed
  have H : d.ScaledMean m g (d.sectorLaw m W b) U := by
    have hj : d.jSite = c.jSite := rfl
    have hh := hy.scaledMean_of_opposite (d:=c.jSite-U) (V:=W) (f:=g) (q:=r) ha hν hν' ht hz (hu' W g r ha)
    rwa [hj,sub_sub_cancel] at hh
  have hn := d.target_mean hy hU ha (hy.splitting ha hν hν' ht hz H) hν hν' ht hz hsum
  exact c.shift_mean (d:=d) rfl h hr' hn

#print axioms strip.differentiated
end XXZ.StringsIX.Resonance.Model
end
