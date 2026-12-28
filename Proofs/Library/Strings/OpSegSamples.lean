import StringsIX.OpSegCoordinates
import StringsIX.OpSegBaxter

/-! Actual Baxter samples and edge scalars at a translated observation
point. The representative is measurable and the possible wrap by
πi contributes only constant factors on the ordered segment. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder.Fusion Complex Finset
set_option maxHeartbeats 1300000
variable {N : ℕ} {z : Point}

theorem open_translates (e : Ends) (hz : z.1 ≠ 0) (b r D L : ℕ)
    (τ : ℂ → ℂ) (c : Fin (N+1) → ℂ) :
    let f := (Q.openEnds L N sinh cosh τ e.η e.plus e.minus).eval c
    Translation (e.sample f (initial e.α z b)) (e.edge L (initial e.α z b))
      (e.sample f (spectral (rotate e.α r z))) (e.edge L (spectral (rotate e.α r z))) (b+r) D := by
  obtain ⟨k,hk⟩ := translated_point e z b r
  obtain ⟨σ,hσ⟩ := int_shift k
  have hv : (initial e.α z b).re ≠ 0 := by
    intro h
    have he := initial_re e.α z b
    rw [h,mul_zero] at he
    exact hz he.symm
  exact hσ.open_translation e hv hk L D τ c

theorem periodic_translates (a φ : ℝ) (z : Point) (b r D L : ℕ)
    (τ : ℂ → ℂ) (c : Fin (N+1) → ℂ) :
    let e := Twisted.grid a
    let f := (Q.periodic L N sinh cosh τ e.η (Q.twist φ)).eval c
    Translation (e.sample f (initial a z b)) (Twisted.edge a φ L (initial a z b))
      (e.sample f (spectral (rotate a r z))) (Twisted.edge a φ L (spectral (rotate a r z))) (b+r) D := by
  obtain ⟨k,hk⟩ := translated_point (Twisted.grid a) z b r
  obtain ⟨σ,hσ⟩ := int_shift k
  exact hσ.periodic_translation hk φ L D τ c

theorem grid_measurable (e : Ends) (j : ℕ) :
    Measurable fun z => e.u (spectral z) j :=
  spectral_measurable.add measurable_const

theorem open_samples (e : Ends) (L : ℕ) (τ : ℂ → ℂ) (c : Fin (N+1) → ℂ) (j : ℕ) :
    let f := (Q.openEnds L N sinh cosh τ e.η e.plus e.minus).eval c
    Measurable (fun z => e.sample f (spectral z) j) ∧
      Measurable (fun z => e.edge L (spectral z) j) := by
  have hu := grid_measurable e
  have hB {g : Point → ℂ} (hg : Measurable g) : Measurable fun z => e.B (g z) := by
    unfold Ends.B Q.ends Q.boundary
    fun_prop
  constructor
  · dsimp only [Ends.sample,Q.Equation.eval,Q.openEnds,dotProduct]
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    have hj := hu j
    fun_prop
  have hr : Measurable fun z => e.r (spectral z) j := by
    unfold Ends.r
    exact Finset.measurable_fun_prod _ fun k _ => (hB (hu k)).div (hB (hu k).neg)
  exact ((hr.mul ((hu j).const_mul 2).csinh).div (hB (hu j).neg)).mul
    ((hu j).csinh.pow_const (2*L))

theorem periodic_samples (a φ : ℝ) (L : ℕ) (τ : ℂ → ℂ) (c : Fin (N+1) → ℂ) (j : ℕ) :
    let e := Twisted.grid a
    let f := (Q.periodic L N sinh cosh τ e.η (Q.twist φ)).eval c
    Measurable (fun z => e.sample f (spectral z) j) ∧
      Measurable (fun z => Twisted.edge a φ L (spectral z) j) := by
  have hu := grid_measurable (Twisted.grid a) j
  constructor
  · dsimp only [Ends.sample,Q.Equation.eval,Q.periodic,dotProduct]
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    fun_prop
  exact measurable_const.mul (hu.csinh.pow_const L)

#print axioms XXZ.StringsIX.Segment.Plane.open_translates
#print axioms XXZ.StringsIX.Segment.Plane.periodic_translates
#print axioms XXZ.StringsIX.Segment.Plane.open_samples
#print axioms XXZ.StringsIX.Segment.Plane.periodic_samples
end XXZ.StringsIX.Segment.Plane
end
