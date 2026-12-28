import StringsIX.NodeEstimate
import StringsIX.CycleIXMultiplier
import StringsIX.AxisPointwise
import StringsIX.CoreLimit

/-! Free ends impose the sum rule eq:sum.  The two return means are built
from the two endpoint vectors in the auxiliary space, so their definitions
do not contain a physical boundary field or twist. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Filter Matrix Finset Product Selection Bond
open scoped Topology
set_option maxHeartbeats 1600000
variable (c : Model)

open Prob
variable {m : ℕ → ℕ} [∀ L, Nonempty (Sector L (m L))]
  {V : ∀ L, Frame L (m L)}
  {f : Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {b z ν : ℝ} {U : ℂ}


def plain : Model := {c with per:=false,b:=0,d:=0}

theorem no_free_multiplier (L : ℕ) :
    ¬ Nonresonant false L c.p c.s c.t 0 0 := by
  rintro ⟨v,hv,hne⟩
  apply hne
  let e := Ends.mk c.t 0 0
  have he (u : ℂ) : e.B u = e.B (-u) := by simp [e,Ends.B,Q.ends,Q.boundary]
  change e.r v c.s = 1
  rw [Ends.r]
  refine prod_eq_one fun j _ => ?_
  rw [he (e.u v j),div_self (e.reflected_ne hv j)]

theorem op_plain (hR : Rellich c.Site) : c.plain.op = 0 := by
  obtain ⟨V,f,q,h⟩ := Selection.select_angle (L:=c.L) (M:=c.N) hR c.hn false 0 0
  exact (c.plain.angle_pointwise (V:=V) (f:=f) (a:=q) h).2.2 (c.no_free_multiplier c.L)

theorem free_rule (hR : ∀ L, Rellich (Sector L (m L)))
    (hc : c.strip) (hU : uniformBulk b z (Real.cos c.t))
    (hf : ∀ L, Fixed false L (m L) c.t 0 0 (V L) (f L) (q L))
    (hs : c.plain.Splitting m f (c.plain.sectorLaw m V b) U)
    (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z) :
    c.mu false b z (Real.cos c.t) + c.mu true b z (Real.cos c.t) = c.jSite - U := by
  have hp : c.plain.strip := hc
  have hM := hp.centered (q:=q) (V:=V) (f:=f) hU hf hν hν' ht hz
  have ha := c.plain.average_N (q:=q) (V:=V) (f:=f) hf hs hM
  apply Prob.sum_at_free (w:=c.plain.sectorLaw m V b)
  refine ha.congr ?_
  filter_upwards with L i
  have ho : (c.plain.withLength m L).op = 0 := (c.withLength m L).op_plain (hR L)
  have hm : (c.plain.withLength m L).m = 1 := c.m_free_update L _
  simp only [scaledN,ho,LinearMap.map_zero,zero_div,zero_sub,hm]
  <;> rfl

def terminalMean (b z : ℝ) (U : ℂ) := (U + c.mu true b z (Real.cos c.t) -
    c.mu false b z (Real.cos c.t)) / 2

theorem target_mean (hc : c.strip) (hU : uniformBulk b z (Real.cos c.t))
    (hf : ∀ L, Fixed c.per L (m L) c.t c.b c.d (V L) (f L) (q L))
    (hs : c.Splitting m f (c.sectorLaw m V b) U)
    (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z)
    (hsum : c.mu false b z (Real.cos c.t) + c.mu true b z (Real.cos c.t) = c.jSite - U) :
    Vanishing (c.sectorLaw m V b) (fun L i => c.scaledN m V L i -
      (1-(c.withLength m L).m)*c.terminalMean b z U) := by
  refine (c.average_N hf hs (hc.centered hU hf hν hν' ht hz)).congr ?_
  filter_upwards with L i
  rw [nav_target hsum]
  rfl

#print axioms op_plain
#print axioms free_rule
#print axioms target_mean
end XXZ.StringsIX.Resonance.Model
end
