import StringsIX.QtmCloseDet
import StringsIX.QtmClosePeriod

/-! The column project uses the reversed spectral orientation.
At u=y+(s+v)η its minors with indices (0,s+v), (v,s) and (0,v)
are respectively q_{s+v}(y), q_{s-v}(y) and q_v(y+sη). -/
noncomputable section
namespace XXZ.StringsIX.QtmClose
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset
open scoped Topology
set_option maxHeartbeats 480000
variable (c : Resonance.Model) {ι : Type} [DecidableEq ι]
variable {n : ℕ} {z : ℝ} {B : Frame ι}

def minor (z : ℝ) (B : Frame ι) (u : ℂ) (i j : ℕ) :=
  B.rev (weights c) z u i j

theorem minor_eval (z : ℝ) (B : Frame ι) (u : ℂ) (i j : ℕ) :
    minor c z B u i j = B.q (weights c) z (j-i) (u-(i+(j:ℂ))*c.eta 0) := by
  rw [minor,Frame.rev,show ((j:ℤ)-(i:ℤ)).toNat = j-i by omega,shift_eta]
  push_cast <;> rfl

theorem minor_period (z : ℝ) (B : Frame ι) (ha : B.a.length = n+n) (u : ℂ) (i j : ℕ) :
    minor c z B u (c.s+i) (c.s+j) = minor c z B u i j := by
  rw [minor_eval,minor_eval,Nat.add_sub_add_left]
  have hs : u-(((c.s+i:ℕ):ℂ)+((c.s+j:ℕ):ℂ))*c.eta 0 =
      u-(i+(j:ℂ))*c.eta 0-2*c.s*c.eta 0 := by push_cast; ring
  rw [hs,q_period c z B ha]

theorem minor_plucker (h : B.Line (weights c) z) (u : ℂ)
    (i j k l : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) :
    minor c z B u i k * minor c z B u j l =
      minor c z B u i l * minor c z B u j k + minor c z B u k l * minor c z B u i j :=
  h.plucker (shift_physical c) (shift_nonzero c) (Int.ofNat_le.mpr hij)
    (Int.ofNat_le.mpr hjk) (Int.ofNat_le.mpr hkl) u

theorem minor_orbit (h : B.Line (weights c) z) (ha : B.a.length = n+n) (u : ℂ)
    (hv : vacuum (weights c) B.ξ B.a (u-c.eta 0) ≠ 0) :
    Orbit (minor c z B u) c.s where
  pos := c.hs
  nonzero := by
    simpa only [minor_eval,Nat.sub_zero,h.one,Nat.cast_zero,Nat.cast_one,zero_add,one_mul]
      using hv
  diagonal := by
    intro i
    rw [minor_eval,Nat.sub_self,B.zero]
  period := fun i j _ => minor_period c z B ha u i j
  plucker := minor_plucker c h u

def ClosesAtOne (B : Frame ι) (z : ℝ) (r : ℂ) : Prop :=
  ∀ y, B.q (weights c) z (c.s+1) y =
    B.q (weights c) z (c.s-1) y + r*B.q (weights c) z 1 (y+c.s*c.eta 0)

def Closure (B : Frame ι) (z : ℝ) (r : ℂ) : Prop :=
  ∀ v, 1 ≤ v → v < c.s → ∀ y, B.q (weights c) z (c.s+v) y =
    B.q (weights c) z (c.s-v) y + r*B.q (weights c) z v (y+c.s*c.eta 0)

variable {r : ℂ}

theorem start_minor (hb : ClosesAtOne c B z r) (u : ℂ) :
    minor c z B u 0 (c.s+1) =
      minor c z B u 1 c.s + r*minor c z B u 0 1 := by
  have he := hb (u-(c.s+(1:ℂ))*c.eta 0)
  simp only [minor_eval,Nat.sub_zero,Nat.cast_zero,Nat.cast_one,Nat.cast_add,zero_add]
  rw [add_comm (1:ℂ) (c.s:ℂ),← show u-(c.s+(1:ℂ))*c.eta 0+c.s*c.eta 0 =
    u-1*c.eta 0 by ring]
  exact he

theorem physical_monodromy (h : B.Line (weights c) z) (ha : B.a.length = n+n)
    (hb : ClosesAtOne c B z r) :
    ∀ᶠ u in codiscrete ℂ,
      (monodromy (minor c z B u) c.s).det = 1 ∧
      (monodromy (minor c z B u) c.s).trace = r := by
  filter_upwards [vacuum_nonzero (shift_nonzero c) B.ξ B.a (c.eta 0)] with u hv
  have ho := minor_orbit c h ha u hv
  exact ⟨ho.det_one,ho.trace_value (start_minor c hb u)⟩

theorem closure_of_first (h : B.Line (weights c) z) (ha : B.a.length = n+n)
    (hb : ClosesAtOne c B z r) : Closure c B z r := by
  intro v hv hvs y
  have hc (d : ℕ) : Continuous (B.q (weights c) z d) :=
    continuous_iff_continuousAt.mpr fun u => (B.analytic _ _ d u).continuousAt
  have hd : Continuous (fun x => B.q (weights c) z (c.s-v) x +
      r*B.q (weights c) z v (x+c.s*c.eta 0)) :=
    (hc (c.s-v)).add (continuous_const.mul ((hc v).comp (continuous_id.add continuous_const)))
  refine continuous_ext (hc (c.s+v)).continuousAt hd.continuousAt ?_
  filter_upwards [vacuum_nonzero (shift_nonzero c) B.ξ B.a
    (c.eta 0-((c.s:ℂ)+v)*c.eta 0)] with x hx
  let u := x+((c.s:ℂ)+v)*c.eta 0
  have hu : u-c.eta 0 = x-(c.eta 0-((c.s:ℂ)+v)*c.eta 0) := by unfold u; ring
  have ho := minor_orbit c h ha u (by rw [hu]; exact hx)
  have he := ho.propagate (start_minor c hb u) hv hvs.le
  simp only [minor_eval,Nat.sub_zero,Nat.cast_zero,Nat.cast_add,zero_add] at he
  rw [show u-((c.s:ℂ)+v)*c.eta 0 = x by unfold u; ring,
    show u-((v:ℂ)+c.s)*c.eta 0 = x by unfold u; ring,
    show u-v*c.eta 0 = x+c.s*c.eta 0 by unfold u; ring] at he
  exact he

#print axioms XXZ.StringsIX.QtmClose.minor_orbit
#print axioms XXZ.StringsIX.QtmClose.physical_monodromy
#print axioms XXZ.StringsIX.QtmClose.closure_of_first
end XXZ.StringsIX.QtmClose
end
