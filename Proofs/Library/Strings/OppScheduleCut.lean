import StringsIX.OppSchedule
import StringsIX.OppOrigin
import StringsIX.VertResult

/-! Strips chosen only by the test point, independently of the path.
In particular J is independent of the finite-length eigenbasis. -/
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

open Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.MetricForm
open Step61.Site.Fusion.Spin.MetricForm.Line
open Complex Segment.Plane.Origin Gibbs.Centered

structure Cut (t : ℝ) (p : Point) (M : ℕ) where
  w : ℂ
  n : ℤ
  side : Bool
  width : ℝ
  lift_eq : Segment.Plane.spectral p = w + (n:ℂ) * (Real.pi:ℂ) * I
  inside : w ∈ Twisted.strip M side t width
  sine : ∀ k : ℕ, 0 < k → k ≤ M+1 →
    0 < Real.cos (phase side) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t)
  dist : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, width ≤ |k*t-j*Real.pi|

namespace Cut
variable {p : Point} {M : ℕ}

theorem obtain_cut (hz : p.1 ≠ 0) (ht : test t (M+2) p) : Nonempty (Cut t p M) := by
  let e : Ends := ⟨t,0,0⟩
  have hh : Segment.Strict (Segment.shifted (H e.α p) 0) 0 (0+(M+2)) := by
    simpa [Segment.shifted,Segment.Strict,e,test] using ht
  obtain ⟨w,n,he,b,δ,hw,hp,hd⟩ := strict_window e hz hh
  exact ⟨⟨w,n,b,δ,by simpa [Ends.u,start_zero,e] using he,hw,hp,hd⟩⟩

variable (X : Cut t p M)
def y := Twisted.height M X.side t X.w
def v := Origin.center X.w X.y
include X in
theorem hi : Product.ScalarQuotient.Interior (M+1) (anisotropy t) :=
  Product.Recovery.interior_nonzero
    (admissible_width (Nat.succ_pos M) X.sine X.dist X.inside.2).positive

def D (b z r : ℝ) := centre X.hi (vertical X.v r) b (Real.cos t) z
def rate (b z : ℝ) :=
  (H t p (M+2) - H t p 0)/2 + (∫ r in (0:ℝ)..X.y, (X.D b z r).im)
end Cut

def physicalRate (t : ℝ) (d : Schedule T) (z : T → ℝ) (D : ℕ) (r : T) (p : Point) : ℝ :=
  if h : Nonempty (Cut t p (D-2)) then h.some.rate (d.coupling r) (z r) else 0

structure Thermal [TopologicalSpace T] (d : Schedule T) (r₀ : T) (t : ℝ) (z ν : T → ℝ) : Prop where
  c : Continuous d.coupling
  field : Continuous z
  init : d.coupling r₀ = 0
  begin_field : z r₀ = 0
  pos : ∀ r, 0 < ν r
  lt : ∀ r, ν r < 1
  freq : ∀ r, Tendsto (fun L => ((d.m r L).val:ℝ)/L) atTop (𝓝 (ν r))
  slope : ∀ r, HasDerivAt (pressure (d.coupling r) (Real.cos t)) (ν r - 1/2) (z r)
  bulk : ∀ r, uniformBulk (d.coupling r) (z r) (Real.cos t)

#print axioms Cut.obtain_cut
#print axioms Cut.hi
end XXZ.StringsIX.Resonance.Opp.General
end
