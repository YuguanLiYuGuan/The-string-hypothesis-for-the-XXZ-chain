import StringsIX.OppIXPrimitiveStrip

/-! The complex number c represents the real directional derivatives
v ↦ Re (c v). We use the full gradient ∂x − i∂y as in the manuscript. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Primitive
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 360000


def Direction (u : ℂ → ℝ) (c z : ℂ) :=
  ∀ v : ℂ, HasDerivAt (fun t : ℝ => u (z + t*v)) (c*v).re 0

variable {u h : ℂ → ℝ} {c d z : ℂ} {f : ℂ → ℂ} {δ : ℝ}

theorem Direction.gradient (hu : Direction u c z) : XXZ.StringsIX.Odd.grad u z = c := by
  rw [XXZ.StringsIX.Odd.grad,(hu 1).deriv,(hu I).deriv,mul_one,mul_I_re]
  apply Complex.ext <;> simp

theorem Direction.vertical (hu : Direction u c z) :
    HasDerivAt (fun t : ℝ => u (z+t*I)) (-c.im) 0 := by
  simpa only [mul_I_re] using hu I

theorem Direction.add (hu : Direction u c z) (hh : Direction h d z) :
    Direction (fun w => u w + h w) (c + d) z := by
  intro v
  rw [add_mul,add_re]
  exact (hu v).add (hh v)

theorem Direction.sub (hu : Direction u c z) (hh : Direction h d z) :
    Direction (fun w => u w - h w) (c - d) z := by
  intro v
  rw [sub_mul,sub_re]
  exact (hu v).sub (hh v)

theorem Direction.half (hu : Direction u c z) :
    Direction (fun w => u w / 2) (c / 2) z := by
  intro v
  rw [div_mul_eq_mul_div]
  have he : ((c*v)/2).re = (c*v).re/2 := by
    simp
  rw [he]
  exact (hu v).div_const 2

theorem Direction.translate {a : ℂ} (hu : Direction u c (z+a)) :
    Direction (fun w => u (w+a)) c z := by
  intro v
  simpa only [add_right_comm z a] using hu v

theorem Direction.origin (hu : Direction (fun w => u (z+w)) c 0) : Direction u c z := by
  intro v
  simpa only [zero_add] using hu v

theorem Direction.congr (hu : Direction u c z) (he : u =ᶠ[𝓝 z] h) : Direction h c z := by
  intro v
  have hc : Tendsto (fun t : ℝ => z+t*v) (𝓝 0) (𝓝 z) := by
    simpa [ContinuousAt] using
      (show Continuous (fun t : ℝ => z+t*v) by fun_prop).continuousAt (x := 0)
  exact (hu v).congr_of_eventuallyEq ((hc.eventually he).mono fun _ e => e.symm)

def height (f : ℂ → ℂ) (z : ℂ) : ℝ := Real.log ‖f z‖

theorem log_direction (ha : DifferentiableAt ℂ f z) (hn : f z ≠ 0) :
    Direction (height f) (logDeriv f z) z := by
  intro v
  have h : HasDerivAt (fun u : ℂ => z+u*v) v ((0:ℝ):ℂ) := by
    simpa using (((hasDerivAt_id' ((0:ℝ):ℂ)).mul_const v).const_add z)
  have hh : HasDerivAt (fun u : ℂ => f (z+u*v)) (deriv f z * v) ((0:ℝ):ℂ) :=
    ha.hasDerivAt.comp_of_eq _ h (by simp)
  rw [logDeriv_apply,div_mul_eq_mul_div]
  simpa only [ofReal_zero,zero_mul,add_zero,height] using
    Segment.Plane.Origin.log_norm (t := 0) hh (by simpa)

theorem Data.profile (hf : Data δ f) (hz : z ∈ band δ) :
    Direction (profile f) (-f z) z := hf.direction hz

theorem shifted_log {φ : ℝ} (ha : DifferentiableAt ℂ f (shift φ z)) (hn : f (shift φ z) ≠ 0) :
    Direction (height (f ∘ shift φ)) (logDeriv f (shift φ z)) z :=
  (log_direction ha hn).translate (a := φ*I)

#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.Direction.gradient
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.Direction.vertical
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.Direction.add
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.Direction.sub
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.Direction.half
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.Direction.translate
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.Direction.origin
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.Direction.congr
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.log_direction
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.Data.profile
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.shifted_log
end XXZ.StringsIX.Resonance.Opp.Primitive
end
