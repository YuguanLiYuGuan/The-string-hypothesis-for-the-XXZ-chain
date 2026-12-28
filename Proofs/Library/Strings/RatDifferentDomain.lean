import StringsIX.RatDifferentWeight
import StringsIX.RatDifferentPlucker
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! The complement of a closed discrete subset of the complex plane
is connected. Use this for each analytic continuation separately. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}

def Away (f : ℂ → ℂ) := ∀ᶠ z in codiscrete ℂ, AnalyticAt ℂ f z

theorem connected {U : Set ℂ} (h : U ∈ codiscrete ℂ) : IsPreconnected U := by
  have hn : Uᶜ.Countable :=
    (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete (mem_codiscrete'.mp h).2
  have hr : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  simpa using (Set.Countable.isConnected_compl_of_one_lt_rank hr hn).2

theorem shift_ne (x c : ℂ) : Tendsto (fun z => z+c) (𝓝[≠] x) (𝓝[≠] (x+c)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_id.add continuousAt_const).tendsto.mono_left
    nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact fun he => hy (add_right_cancel he)

theorem Away.translate (h : Away f) (c : ℂ) : Away (fun z => f (z+c)) := by
  apply eventually_codiscrete_iff_forall_eventually_nhdsNE.mpr
  intro x
  filter_upwards [(shift_ne x c).eventually (h.filter_mono (nhdsNE_le_codiscrete _))] with z hz
  exact hz.comp (f:=fun w => w+c) (x:=z) (analyticAt_id.add analyticAt_const)

theorem Away.from_meromorphic (h : ∀ z, MeromorphicAt f z) : Away f :=
  eventually_codiscrete_iff_forall_eventually_nhdsNE.mpr fun z => (h z).eventually_analyticAt

theorem Away.log (W : Q.Weights) : Away (logDeriv (phi W)) :=
  Away.from_meromorphic fun z => ((phi_analytic W z).deriv.meromorphicAt.div
    (phi_analytic W z).meromorphicAt)

theorem Away.site_shift (W : Q.Weights) (c : ℂ) :
    Away (fun z => site (phi W) W.η (W.s W.η) (z+c)) := by
  have he : (fun z => site (phi W) W.η (W.s W.η) (z+c)) =
      (fun z => W.s W.η * (logDeriv (phi W) (z+(c+W.η)) -
        logDeriv (phi W) (z+(c-W.η)))) := by
    funext z
    simp only [site,add_assoc,add_sub_assoc]
  rw [he]
  filter_upwards [(Away.log W).translate (c+W.η),(Away.log W).translate (c-W.η)] with z hp hm
  exact analyticAt_const.mul (hp.sub hm)

theorem Away.difference (W : Q.Weights) : Away (plus W - minus W) := by
  have hn : minus W = (fun z => site (phi W) W.η (W.s W.η) (z+ -W.η)) := by
    funext z; rw [minus,sub_eq_add_neg]
  rw [hn]
  filter_upwards [Away.site_shift W W.η,Away.site_shift W (-W.η)] with z hp hm
  exact hp.sub hm

namespace Impurity
variable {η : ℂ} {I : Impurity η}

structure Global (I : Impurity η) : Prop where
  functions : ∀ d, Away (I.Z d)
  derivatives : ∀ d, Away (I.Zb d)

theorem Global.pair (h : I.Global) (i j : ℤ) : Away (I.F i j) :=
  (h.functions _).translate _

theorem Global.pair_b (h : I.Global) (i j : ℤ) : Away (I.Fb i j) :=
  (h.derivatives _).translate _

theorem Global.residual (h : I.Global) (hm : MeromorphicAt g 0) (hg : Away g) (d : ℕ) :
    Away (I.form g hm d).residual := by
  let k : ℤ := ↑(max d 1)
  filter_upwards [h.pair (-1) k,h.pair 1 k,h.pair_b (-1) k,h.pair_b 1 k,hg]
    with z hA hB hU hV hf
  exact ((hU.add (hf.mul hA)).mul hB).sub (hV.mul hA)

def Global.region (h : I.Global) (hm : MeromorphicAt g 0) (hg : Away g) (d : ℕ) :
    Region (I.form g hm d) η where
  U := {z | AnalyticAt ℂ (I.form g hm d).residual z}
  connected := connected (h.residual hm hg d)
  puncture := (h.residual hm hg d).filter_mono (nhdsNE_le_codiscrete _)
  atShift := (shift_ne 0 (-(2*η))).eventually
    ((h.residual hm hg d).filter_mono (nhdsNE_le_codiscrete _))
  analytic := fun _ hz => hz

end Impurity

#print axioms XXZ.AnnalsGibbs.Distinct.connected
#print axioms XXZ.AnnalsGibbs.Distinct.Away.translate
#print axioms XXZ.AnnalsGibbs.Distinct.Away.difference
#print axioms XXZ.AnnalsGibbs.Distinct.Impurity.Global.residual
#print axioms XXZ.AnnalsGibbs.Distinct.Impurity.Global.region
end XXZ.AnnalsGibbs.Distinct
end
