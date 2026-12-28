import StringsIX.OpSegCoordinates
import StringsIX.XiRates
import AnnalsGibbs.PVIIIScalar

/-! For fixed observation point and shift, the logarithm of the
boundary coefficient disappears after division by the length.
This identifies the rate of the actual open and periodic edge factors. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder.Fusion Complex Filter
open scoped Topology
set_option maxHeartbeats 1250000
variable {X : Type*} {l : Filter X} {L : X → ℕ}

theorem weighted_power (hL : Tendsto L l atTop) {c v : ℂ} (hc : c ≠ 0) (hv : v ≠ 0) :
    Rate l (fun y => (L y:ℝ)) (fun y => c * v ^ L y) (Real.log ‖v‖) := by
  have hs := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hL
  have hh := ((tendsto_const_nhds (x:=Real.log ‖c‖)).div_atTop hs).add_const (Real.log ‖v‖)
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with y hy
  rw [Function.comp_apply,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hc)
    (norm_ne_zero_iff.mpr (pow_ne_zero _ hv)),norm_pow,Real.log_pow,add_div,
    mul_div_cancel_left₀ _ (show (L y:ℝ) ≠ 0 by positivity)]

theorem initial_ne {z : Point} (hz : z.1 ≠ 0) (a : ℝ) (b : ℕ) :
    (initial a z b).re ≠ 0 := by
  intro h
  have he := initial_re a z b
  rw [h,mul_zero] at he
  exact hz he.symm

theorem open_edge_rate (hL : Tendsto L l atTop) (e : Ends) {z : Point} (hz : z.1 ≠ 0)
    (b k : ℕ) :
    Rate l (fun y => ((2*L y:ℕ):ℝ)) (fun y => e.edge (L y) (initial e.α z b) k)
      (shifted (H e.α z) b k) := by
  have h₂ : Tendsto (fun y => 2*L y) l atTop :=
    tendsto_atTop_mono (fun y => show L y ≤ 2*L y by omega) hL
  rw [← initial_height e z b k]
  exact weighted_power h₂ (e.coeff_ne (initial_ne hz _ _) k) (e.bulk_ne (initial_ne hz _ _) k)

theorem periodic_edge_rate (hL : Tendsto L l atTop) (a φ : ℝ) {z : Point} (hz : z.1 ≠ 0)
    (b k : ℕ) :
    Rate l (fun y => (L y:ℝ)) (fun y => Twisted.edge a φ (L y) (initial a z b) k)
      (shifted (H a z) b k) := by
  have hh := initial_height (Twisted.grid a) z b k
  change Real.log ‖sinh ((Twisted.grid a).u (initial a z b) k)‖ = shifted (H a z) b k at hh
  rw [← hh]
  exact weighted_power hL (inv_ne_zero (pow_ne_zero k (Twisted.twist_ne φ)))
    ((Twisted.grid a).bulk_ne (initial_ne hz _ _) k)

#print axioms XXZ.StringsIX.Segment.Plane.open_edge_rate
#print axioms XXZ.StringsIX.Segment.Plane.periodic_edge_rate
end XXZ.StringsIX.Segment.Plane
end
