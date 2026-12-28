import StringsIX.OppIXOpenWeight
import StringsIX.OppSpin

/-! Specialize the two-pass formula to the physical open chain.
All sectors and all Baxter zeros are allowed. Here G is Spin.scalar
(s-1) η (w/2), and h₀ hₛ stays at w during differentiation. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Complex Filter Matrix AnnalsGibbs.Q.Generic AnnalsGibbs.Gibbs.Bond
open scoped Topology
set_option maxHeartbeats 710000
variable (c : Model)

abbrev OpenAux := Terms (c.s-1) (c.s-1)

def openWeight := Opp.edgeWeight (c.ends c.t) (c.s-1) (c.w/2)

theorem openWeight_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : c.OpenAux,
      ‖c.openWeight t 0‖ + ‖deriv (c.openWeight t) 0‖ ≤ C :=
  Opp.edgeWeight_bound (c.ends c.t) (c.s-1) (c.w/2)

theorem openWeight_diff (t : c.OpenAux) : DifferentiableAt ℂ (c.openWeight t) 0 :=
  Opp.edgeWeight_diff (c.ends c.t) (by rw [← c.x0]; exact c.x0_off) t

theorem openWeight_length (m : ℕ → ℕ) (L : ℕ) :
    (c.withLength m L).openWeight = c.openWeight := rfl

theorem open_nodeDen (hp : c.per = false) :
    c.nodeDen 0 = (c.ends c.t).edge c.L (c.w/2) 0 *
      (c.ends c.t).edge c.L (c.w/2) (c.s-1+1) := by
  have h (j : ℕ) : c.h 0 j = (c.ends c.t).edge c.L (c.w/2) j := by
    rw [← c.atW0,c.h_at,c.x0,ite_eq_right (by simp [hp])]
  change c.h 0 0 * c.h 0 c.s = _
  rw [h,h,show c.s-1+1 = c.s by have := c.hs; omega]

theorem oppositeSpin_open (hp : c.per = false) :
    c.oppositeSpin =ᶠ[𝓝 0] Opp.series c.L (I*c.t) (c.w/2)
      (Spin.scalar (c.s-1) (I*c.t) (c.w/2)) c.openWeight := by
  have hu : (c.w/2).re ≠ 0 := by rw [← c.x0]; exact c.x0_off
  filter_upwards [Opp.open_reorder (c.ends c.t) c.hn hu (c.s-1) c.L] with z hz
  have h₁ : c.x (z/2) = c.w/2+z/4 := by unfold x; ring
  have h₂ : c.x (-z/2) = c.w/2-z/4 := by unfold x; ring
  rw [oppositeSpin,c.open_nodeDen hp,fullFusion,fullFusion,ite_eq_right (by simp [hp]),
    ite_eq_right (by simp [hp]),h₁,h₂]
  exact hz

theorem oppositeSpin_open_diff (hp : c.per = false) (x y : Bits c.L) :
    DifferentiableAt ℂ (fun z => c.oppositeSpin z x y) 0 := by
  apply (Opp.series_diff c.L (I*c.t) (c.w/2)
    (Spin.scalar (c.s-1) (I*c.t) (c.w/2)) c.openWeight_diff x y).congr_of_eventuallyEq
  exact (c.oppositeSpin_open hp).mono fun _ hz => congrArg (fun T : c.Full => T x y) hz

theorem oppositeSpin_open_error (hp : c.per = false) (d : ℂ) :
    derivM c.oppositeSpin - (c.multiplicity*(c.L:ℂ)*d) • c.oppositeSpin 0 =
      ∑ t, Opp.insertion c.L (I*c.t) (c.w/2) (Spin.scalar (c.s-1) (I*c.t) (c.w/2))
        d c.openWeight t := by
  have he := c.oppositeSpin_open hp
  have hd : derivM c.oppositeSpin = derivM (Opp.series c.L (I*c.t) (c.w/2)
      (Spin.scalar (c.s-1) (I*c.t) (c.w/2)) c.openWeight) := by
    ext x y
    have h : (fun z => c.oppositeSpin z x y) =ᶠ[𝓝 0] (fun z =>
        Opp.series c.L (I*c.t) (c.w/2) (Spin.scalar (c.s-1) (I*c.t) (c.w/2))
          c.openWeight z x y) := he.mono fun _ hz => congrArg (fun T : c.Full => T x y) hz
    exact h.deriv_eq
  rw [hd,he.eq_of_nhds,multiplicity,ite_eq_right (by simp [hp])]
  exact Opp.series_error c.L (I*c.t) (c.w/2)
    (Spin.scalar (c.s-1) (I*c.t) (c.w/2)) d c.openWeight_diff

variable {V : c.Basis} {f : c.Eigenvalues} {a : c.Polys}

theorem opposite_open_eigen (hp : c.per = false)
    (hf : Fixed c.per c.L c.N c.t c.b c.d V f a) (d : ℂ) (i : c.Site) :
    c.element V i (c.sectorPart
      (derivM c.oppositeSpin - (c.multiplicity*(c.L:ℂ)*d) • c.oppositeSpin 0)) =
      deriv (c.oppositeP (f i)) 0 - c.multiplicity*(c.L:ℂ)*d*c.product (f i) := by
  have h₁ := c.oppositeSpin_deriv hf (c.oppositeSpin_open_diff hp) i
  have h₂ := (c.oppositeSpin_action hf i).self_of_nhds
  rw [c.oppositeP_zero] at h₂
  rw [c.sectorPart_sub,c.sectorPart_smul,map_sub,map_smul,smul_eq_mul]
  have e (T : c.Full) (r : ℂ)
      (h : T *ᵥ (liftVector (spinBasis V i)).ofLp =
        r • (liftVector (spinBasis V i)).ofLp) :
      c.element V i (c.sectorPart T) = r := by
    exact c.element_eigen V i
      (c.project_eigen (V:=V) (T:=T) (r:=r) (i:=i) (WithLp.ofLp_injective 2 h))
  rw [e _ _ h₁,e _ _ h₂]

theorem opposite_open_scaled (hp : c.per = false) (hL : 0 < c.L)
    (hf : Fixed c.per c.L c.N c.t c.b c.d V f a) (d : ℂ) (i : c.Site) :
    deriv (c.oppositeP (f i)) 0 / (c.multiplicity*(c.L:ℂ)) - d * c.product (f i) =
      ∑ t, c.element V i (c.sectorPart (Opp.insertion c.L (I*c.t) (c.w/2)
        (Spin.scalar (c.s-1) (I*c.t) (c.w/2)) d c.openWeight t)) /
          (c.multiplicity*(c.L:ℂ)) := by
  have hr : c.multiplicity*(c.L:ℂ) ≠ 0 := by
    have hn : (c.L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    simp [multiplicity,hp,hn]
  rw [← Finset.sum_div,← map_sum,← c.sectorPart_sum,← c.oppositeSpin_open_error hp,
    c.opposite_open_eigen hp hf d i,sub_div,mul_assoc (c.multiplicity*(c.L:ℂ)),mul_div_cancel_left₀ _ hr]

#print axioms XXZ.StringsIX.Resonance.Model.openWeight_bound
#print axioms XXZ.StringsIX.Resonance.Model.openWeight_diff
#print axioms XXZ.StringsIX.Resonance.Model.openWeight_length
#print axioms XXZ.StringsIX.Resonance.Model.open_nodeDen
#print axioms XXZ.StringsIX.Resonance.Model.oppositeSpin_open
#print axioms XXZ.StringsIX.Resonance.Model.oppositeSpin_open_diff
#print axioms XXZ.StringsIX.Resonance.Model.oppositeSpin_open_error
#print axioms XXZ.StringsIX.Resonance.Model.opposite_open_eigen
#print axioms XXZ.StringsIX.Resonance.Model.opposite_open_scaled
end XXZ.StringsIX.Resonance.Model
end
