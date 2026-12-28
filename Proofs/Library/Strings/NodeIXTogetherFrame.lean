import StringsIX.OppScheduleFinal
import StringsIX.NodeGibbs
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! The logarithmic derivative in the same table as the path of Gibbs
laws. The variable of differentiation is w. The spectral parameter of
the first vertex is w/2, so the argument of Q is w − it. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.General
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion Selection
open AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Q.Generic
open Segment.Plane Filter Prob Model
open scoped Topology Classical
set_option maxHeartbeats 1200000
variable {per : Bool} {t a g : ℝ} {T : Type}

def node (f : Family T Index) (r : T) (w : ℂ) (j : Sigma Index) : ℂ :=
  deriv (fun u : ℂ => f.q r j (u/2) 0) w / f.q r j (w/2) 0 / (f.scale j:ℂ)

theorem node_coordinate (f : Family T Index) (r : T) (x : Segment.Plane.Point) (j : Sigma Index) :
    node f r (2*Segment.Plane.spectral x) j =
      deriv (fun u : ℂ => f.q r j (u/2) 0) (2*Segment.Plane.spectral x) / f.Q r j x 0 / (f.scale j:ℂ) := by
  rw [node,mul_div_cancel_left₀ _ two_ne_zero]
  rfl

namespace Frames
variable (G : Frames per t a g) (d : Schedule T) (r₀ r : T)

def chain : Family T Index :=
  if per then G.table.periodicSystem d r₀ t a
  else G.table.openSystem d r₀ (Ends.mk t a g)

theorem chain_w : (G.chain d r₀).w r = G.activeWeights d r := by
  cases per <;> rfl

theorem chain_scale (j : Sigma Index) :
    ((G.chain d r₀).scale j:ℂ) = mult per * (j.1:ℂ) := by
  rw [← scale_cast]
  cases per
  · change (((2*j.1:ℕ):ℝ):ℂ) = ((2*(j.1:ℝ):ℝ):ℂ)
    norm_cast
  rfl

theorem chain_vertex (j : Sigma Index) (v : ℂ) (i : ℕ) :
    (G.chain d r₀).q r j v i =
      vertex per t a g (G.F j.1 j.2.1) (G.Q j.1 j.2.1) j.2.2 v i := by
  cases per <;> rfl

theorem first_vertex (j : Sigma Index) (w : ℂ) :
    (G.chain d r₀).q r j (w/2) 0 =
      polynomial per j.1 j.2.1 t a g (G.F j.1 j.2.1) (G.Q j.1 j.2.1) j.2.2
        (w-Complex.I*t) := by
  rw [G.chain_vertex,vertex,Ends.sample,Ends.u_zero,mul_div_cancel₀ _ two_ne_zero]
  rfl

/-- For twisted chains the same sign multiplies the derivative and
the polynomial. This permits either representative of a strip crossing π. -/
theorem node_shift (j : Sigma Index) (w : ℂ) (n : ℤ) :
    node (G.chain d r₀) r (w+2*(n*(Real.pi:ℂ)*Complex.I)) j =
      node (G.chain d r₀) r w j := by
  let δ := n*(Real.pi:ℂ)*Complex.I
  let F := fun u : ℂ => (G.chain d r₀).q r j (u/2) 0
  let σ := signAt per j.2.1.val ((-1:ℂ)^n.natAbs)
  have hσ : σ ≠ 0 := signAt_nonzero (integer_shift n) _ _
  have h (u : ℂ) : F (u+2*δ) = σ * F u := by
    dsimp only [F]
    rw [show (u+2*δ)/2 = u/2+δ by ring,G.chain_vertex,G.chain_vertex]
    exact vertex_translate (integer_shift n) _ _ _ _ _ _ _ _ _
  change deriv F (w+2*δ) / F (w+2*δ) / _ = deriv F w / F w / _
  rw [← deriv_comp_add_const F (2*δ) w,funext h,deriv_const_mul_field,h,
    mul_div_mul_left _ _ hσ]

variable {c : Model} (A : Frames c.per c.t c.b c.d)
theorem node_inject (j : Sigma (fun L => Sector L (d.m r L))) :
    node (A.chain d r₀) r c.w (inject d r j) =
      c.evaluated (m:=fun L => (d.m r L).val) (fun L => A.Q L (d.m r L)) j.1 j.2 := by
  rw [node,A.chain_scale,funext (A.first_vertex d r₀ r (inject d r j)),
    deriv_comp_sub_const,A.first_vertex]
  let u := c.withLength (fun L => (d.m r L).val) j.1
  have he : polynomial c.per j.1 (d.m r j.1) c.t c.b c.d (A.F j.1 (d.m r j.1))
      (A.Q j.1 (d.m r j.1)) j.2 = u.poly (A.Q j.1 (d.m r j.1) j.2) :=
    u.polynomial_eq c.t _ _ _
  dsimp only [inject,Schedule.label]
  rw [he]
  rfl

/-- Only sectors carrying mass at r need to be prescribed. -/
theorem node_limit (hs : c.strip)
    (hr : ∀ L, Rellich (Sector L (d.m r L)))
    (hA : ∀ L, Prescribed c.per L (d.m r L) c.p c.s c.t c.b c.d
      (A.V L (d.m r L)) (A.F L (d.m r L)) (A.Q L (d.m r L)))
    {ν z : ℝ} (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hm : Tendsto (fun L => ((d.m r L).val:ℝ)/L) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure (d.coupling r) (Real.cos c.t)) (ν-1/2) z)
    (hu : uniformBulk (d.coupling r) z (Real.cos c.t))
    (hn : ∀ j, (A.chain d r₀).q r j (c.w/2) 0 ≠ 0) :
    Tendsto (node (A.chain d r₀) r c.w) (large ((A.chain d r₀).w r))
      (𝓝 (c.terminalMean (d.coupling r) z (c.jSite-hs.meanOpp (d.coupling r) z))) := by
  let : ∀ L, Nonempty (Sector L (d.m r L)) :=
    fun L => sector_index_nonempty (d.le (fun _ => r) L)
  let m := fun L => (d.m r L).val
  have he (L : ℕ) (i : Sector L (d.m r L)) :
      (c.withLength m L).poly (A.Q L (d.m r L) i) (c.w-Complex.I*c.t) ≠ 0 := by
    rw [← (c.withLength m L).polynomial_eq c.t (A.F L (d.m r L)) (A.Q L (d.m r L)) i]
    have h := hn ⟨L,d.m r L,i⟩
    rw [A.first_vertex] at h
    exact h
  rw [A.chain_w,A.large_eq,tendsto_map'_iff]
  simp only [Function.comp_def,node_inject]
  exact hs.logarithmic_limit (m:=m) hr hA hν hν' hm hz hu he

#print axioms XXZ.StringsIX.Resonance.Opp.General.node_coordinate
#print axioms chain_w
#print axioms chain_scale
#print axioms chain_vertex
#print axioms first_vertex
#print axioms node_shift
#print axioms node_inject
#print axioms node_limit
end Frames
end XXZ.StringsIX.Resonance.Opp.General
end
