import StringsIX.JoinSobolev
import StringsIX.SelectPaths

/-! Differentiate the finite logarithmic potential before passing to a
weak limit. Both escape directions are included with multiplicity. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Complex
open scoped Topology
set_option maxHeartbeats 900000

theorem Empirical.direction {L M : ℕ} {per : Bool} {m : Measure Point}
    (h : Empirical per L M m) (c v : ℂ) :
    ∀ᵐ w ∂volume,
      HasDerivAt (fun t : ℝ => ∫ u, projectedKernel id (w+c+(t:ℂ)*v) u ∂m)
        (∫ u, differential id v (w+c) u ∂m) 0 := by
  have hq := hyperbolic_derivative_kernel v
  unfold Empirical at h
  split at h
  · obtain ⟨r,j,k,u,_,rfl⟩ := h
    exact hq.empirical _ _ _ c
  obtain ⟨r,j,u,_,rfl⟩ := h
  exact hq.empirical _ _ _ c

theorem PotentialIdentity.logarithmic {L M d : ℕ} {m : Measure Point} {Q : ℂ → ℂ}
    {w v : ℂ} (h : PotentialIdentity L M d Q (projectedKernel id) m)
    (hn : Q w ≠ 0) (hq : DifferentiableAt ℂ Q w)
    (hd : HasDerivAt (fun t : ℝ => ∫ u, projectedKernel id (w+(t:ℂ)*v) u ∂m)
      (∫ u, differential id v w u ∂m) 0) :
    (∫ u, differential id v w u ∂m) =
      (deriv Q w / Q w / ((d:ℂ)*L) * v).re := by
  obtain ⟨_,_,C,hC⟩ := h
  have ha : HasDerivAt (fun z : ℂ => w+z*v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).mul_const v).const_add w
  have hb := (show HasDerivAt Q (deriv Q w) (w+0*v) by
    simpa using hq.hasDerivAt).comp (0:ℂ) ha
  have ht := ((log_along hb (by simpa [Function.comp] using hn)).const_mul
    (((d:ℝ)*L)⁻¹)).add_const C
  have he : (∫ u, differential id v w u ∂m) =
      ((d:ℝ)*L)⁻¹ * ((deriv Q w*v)/(Q w)).re := by
    have hw : ContinuousAt (fun t : ℝ => w+(t:ℂ)*v) 0 := by fun_prop
    have hz : ContinuousAt Q (w+((0:ℝ):ℂ)*v) := by simpa using hq.continuousAt
    apply hd.unique
    simp only [Function.comp_apply,zero_mul,add_zero] at ht
    refine ht.congr_of_eventuallyEq ?_
    filter_upwards [(hz.comp (f:=fun t : ℝ => w+(t:ℂ)*v) hw).eventually_ne (by simpa using hn)] with t hne
    exact hC _ hne
  rw [he,show deriv Q w / Q w / ((d:ℂ)*L) * v =
    ((((d:ℝ)*L)⁻¹:ℝ):ℂ) * (deriv Q w*v/Q w) by push_cast; ring]
  simp [Complex.mul_re]

#print axioms Empirical.direction
#print axioms PotentialIdentity.logarithmic
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
