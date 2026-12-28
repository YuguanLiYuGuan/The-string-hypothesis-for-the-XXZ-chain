import StringsIX.OppScheduleCut
import StringsIX.OppIXMidIdentity
import StringsIX.OppIXMidPeriod
import StringsIX.OppUnshift
import StringsIX.VertShift

/-! Lift a fixed-sector estimate into the table without requiring
probability estimates in any other sector. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.General
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Q.Generic
open Segment.Plane Filter Prob
open scoped Topology Classical
set_option maxHeartbeats 700000
variable {per : Bool} {t a g : ℝ} {T : Type}

open Model

open Segment.Plane.Origin
variable [TopologicalSpace T] {d : Schedule T} {z ν : T → ℝ} {r₀ : T}
variable {p : Point} {M : ℕ}

namespace Frames
variable (G : Frames per t a g) (X : Cut t p M)
def valueAt (i : ℕ) (j : Sigma Index) (u : ℂ) :=
  factor per (M+1) j.1 t a g (G.table.eigen j.1 j.2) i (u+(X.n:ℂ)*(Real.pi:ℂ)*Complex.I)
def invAt (j : Sigma Index) (x : ℝ) :=
  product per (M+1) j.1 t a g (vertical X.v x) (G.table.eigen j.1 j.2)

theorem difference_table (hn : Complex.sinh (Complex.I*t) ≠ 0) (ht : 0 ≤ t)
    (h : Thermal d r₀ t z ν) (r : T) :
    Difference (large (G.activeWeights d r)) (fun j => scale per j.1)
      X.v X.y (G.valueAt X 0) (G.valueAt X 1) (G.invAt X) (X.D (d.coupling r) (z r)) := by
  let : ∀ L, Nonempty (Sector L (d.m r L)) :=
    fun L => sector_index_nonempty (d.le (fun _ => r) L)
  have hf := fun L => G.fixed L (d.m r L)
  have hh := original_difference (m:=fun L => (d.m r L).val)
    hn ht hf (d.le (fun _ => r)) X.sine X.dist (h.bulk r) (h.pos r) (h.lt r)
    (h.freq r) (h.slope r) X.hi X.inside
    (Eventually.of_forall fun j => at_origin (hf j.1) j.2 X.inside.1 M X.side)
  rw [large_eq]
  apply Difference.project
  have hv : X.v.re ≠ 0 := by simpa [Cut.v,Origin.center] using X.inside.1
  apply hh.scale_both hv (fun j => multiplier per j.1 X.n)
    (fun j => norm_pos_iff.mp (by rw [multiplier_norm];exact one_pos))
  · exact fun j _ hu => factor_period (hf j.1) j.2 hu X.n (M+1) 0
  exact fun j _ hu => factor_period (hf j.1) j.2 hu X.n (M+1) 1

#print axioms difference_table
end Frames
end XXZ.StringsIX.Resonance.Opp.General
end
