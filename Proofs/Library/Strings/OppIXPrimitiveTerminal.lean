import StringsIX.OppIXPrimitiveEdge
import StringsIX.CoreAngle

/-! At the terminal length D t = p π, the edge correction vanishes
identically. Coprimality is needed for the strict strip estimates only. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Primitive
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 360000


open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Inversion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Spin.MetricForm Spin.MetricForm.Line
open Reorder Reorder.Fusion Reorder.Fusion.Selection WithLp Q.Generic
open Resonance.Model Resonance.Opp.General

open XXZ.StringsIX.SplitIX InnerProductSpace
open scoped ComplexConjugate

variable {M : ℕ} {t δ : ℝ} {phaseBit : Bool} {w : ℂ} {F : ℂ → ℂ}

variable {s p : ℕ}

theorem terminal_site (ht : ((M+2:ℕ):ℝ)*t = p*Real.pi) (phaseBit : Bool) (w : ℂ) :
    site M t phaseBit (M+2) w = (-1:ℂ)^p * site M t phaseBit 0 w := by
  have he : ((M+2:ℕ):ℂ)*(Twisted.grid t).η = p*(Real.pi:ℂ)*I := by
    have hh := congrArg Complex.ofReal ht
    rw [ofReal_mul,ofReal_natCast,ofReal_mul,ofReal_natCast] at hh
    rw [← hh,Ends.η,Twisted.grid]
    dsimp
    ring
  rw [site,site,Ends.u_zero,Ends.u,he,Ends.sinh_period]

theorem terminal_edge (ht : ((M+2:ℕ):ℝ)*t = p*Real.pi) (phaseBit : Bool) :
    edge M t phaseBit (M+2) = edge M t phaseBit 0 := by
  funext w
  simp [edge,height,terminal_site ht]

theorem terminal_integrated (ht : ((M+2:ℕ):ℝ)*t = p*Real.pi) (phaseBit : Bool)
    (F : ℂ → ℂ) : integrated M t phaseBit F = profile F := by
  funext w
  simp [integrated,terminal_edge ht]

theorem terminal_gradient (ht : ((M+2:ℕ):ℝ)*t = p*Real.pi) (phaseBit : Bool)
    (hf : Data δ F) (hw : w ∈ band δ) :
    XXZ.StringsIX.Odd.grad (integrated M t phaseBit F) w = -F w := by
  rw [terminal_integrated ht]
  exact hf.gradient hw

theorem terminal_vertical (ht : ((M+2:ℕ):ℝ)*t = p*Real.pi) (phaseBit : Bool)
    (hf : Data δ F) (hw : w ∈ band δ) :
    HasDerivAt (fun y : ℝ => integrated M t phaseBit F (w+y*I)) (F w).im 0 := by
  rw [terminal_integrated ht]
  exact hf.vertical hw

theorem width_pos (hs : 2 ≤ s) : 0 < Real.pi / (s:ℝ) :=
  div_pos Real.pi_pos (by exact_mod_cast (show 0 < s by omega))

theorem angle_nonneg (hs : 2 ≤ s) (ht : (s:ℝ)*t = p*Real.pi) : 0 ≤ t := by
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < s by exact_mod_cast (show 0 < s by omega))
  rw [ht]
  positivity

theorem terminal_sign (hs : 2 ≤ s) (hp : p.Coprime s) (ht : (s:ℝ)*t = p*Real.pi) :
    ∀ k : ℕ, 0 < k → k ≤ s-2+1 →
      0 < Real.cos (Line.phase (Gauge.pick p)) * Real.sin (k*t) *
        Real.sin (((s-2+2-k:ℕ):ℝ)*t) := by
  have hu := Gauge.admissible hs hp ht (show |(0:ℝ)| < Real.pi/s by
    rw [abs_zero]; exact width_pos hs)
  have he : Real.cos (Line.phase (Gauge.pick p)) = Line.parity (Gauge.pick p) := by
    cases Gauge.pick p <;> simp [Line.phase,Line.parity]
  rintro (_|j) hj hk
  · omega
  rw [he,show s-2+2-(j+1) = s-2+1-j by omega,Nat.cast_succ]
  exact hu.positive j (by omega)

theorem terminal_distance (hs : 2 ≤ s) (hp : p.Coprime s) (ht : (s:ℝ)*t = p*Real.pi) :
    ∀ k : ℕ, 0 < k → k ≤ s-2+1 → ∀ j : ℤ, Real.pi/s ≤ |k*t-j*Real.pi| := by
  intro k hk hk' j
  by_contra! he
  have hi : |j*Real.pi-k*t| < Real.pi/s := by rwa [abs_sub_comm]
  apply Gauge.shifted_sine hp ht hk (by omega) hi
  rw [sub_add_cancel,Real.sin_int_mul_pi]

#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.terminal_site
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.terminal_edge
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.terminal_integrated
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.terminal_gradient
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.terminal_vertical
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.width_pos
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.angle_nonneg
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.terminal_sign
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.terminal_distance
end XXZ.StringsIX.Resonance.Opp.Primitive
end
