import AFOPhysical
import AnnalsGibbs.ClaudeTBAImpL

/-! Alternative derivation of the temperature derivative, using the first row literally. -/
noncomputable section
open MeasureTheory Filter Set BoundedContinuousFunction
open scoped Classical Real Topology ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane.Direct

variable {α : ℝ} {J j : ℕ}


theorem h_first (h : Complete α J) (b z x : ℝ) :
    HasDerivAt (fun y => hE α y z 1 x)
      (4 * π * Real.sin (π * α) * (hole α b z 1).fn x) b := by
  have dd := (Imp.finite_deriv h.isLen le_rfl h.one_le b z x).const_add (lP0 α z 1)
  have he : HasDerivAt (fun y => lE α y z 1 x)
      (4 * π * Real.sin (π * α) * (tot α b z 1).fn x) b := by
    rw [show (row α 1).σ = 1 by rfl, mul_one] at dd
    exact dd
  have hp := planeSol h.pos h.le_half b z
  rw [← h.isLen.eq_len] at hp
  have hh : (hole α b z 1).fn x =
      qP α z 1 (lE α b z 1 x) * (tot α b z 1).fn x :=
    hp.hole 1 le_rfl (by exact_mod_cast h.one_le) x
  simp only [hE_apply α _ z le_rfl, hh]
  have key := (hasDerivAt_hP α z le_rfl (lE α b z 1 x)).comp b he
  rw [mul_left_comm] at key
  exact key

set_option maxHeartbeats 440000 in
theorem first_integral (h : Complete α J) (b z : ℝ) :
    HasDerivAt (fun y => conv (sP α) (hE α y z 1) 0)
      (4 * π * Real.sin (π * α) * conv (sP α) (hole α b z 1).fn 0) b := by
  let c := 4 * π * Real.sin (π * α)
  have ht : ((1:ℕ):ℕ∞) ≤ (J:ℕ∞) := by exact_mod_cast h.one_le
  have hp := Continuous.comp (g := fun p : ℝ × ℝ => hole α p.1 p.2 1)
    (f := fun y : ℝ => (y,z)) (continuous_sol h.isLen le_rfl ht).2.2
    (continuous_id.prodMk continuous_const)
  obtain ⟨M,hM⟩ := (isCompact_closedBall b 1).exists_bound_of_continuousOn hp.continuousOn
  have hs := (den_sP h.pos).int
  have hi (g : ℝ →ᵇ ℝ) := mul_bdd_int hs ((half_sP h.pos).bm g)
  have hd (y x : ℝ) : HasDerivAt (fun t => sP α x * hE α t z 1 x)
      (c * (sP α x * (hole α y z 1).fn x)) y := by
    rw [mul_left_comm c]
    exact (h_first h y z x).const_mul (sP α x)
  have hb (x y : ℝ) (hy : y ∈ Metric.closedBall b 1) :
      ‖c * (sP α x * (hole α y z 1).fn x)‖ ≤ ‖c‖ * (‖sP α x‖ * M) := by
    rw [norm_mul,norm_mul (sP α x)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((Real.norm_eq_abs _).le.trans (((hole α y z 1).abs_le_norm x).trans (hM y hy)))
      (norm_nonneg _)) (norm_nonneg _)
  simp_rw [conv_zero, ← integral_const_mul]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y x => sP α x * hE α y z 1 x)
    (F' := fun y x => c * (sP α x * (hole α y z 1).fn x))
    (μ := volume) (Metric.closedBall_mem_nhds b zero_lt_one)
    (Eventually.of_forall fun t => (hi (hE α t z 1)).aestronglyMeasurable)
    (hi (hE α b z 1)) ((hi (hole α b z 1).fn).const_mul c).aestronglyMeasurable
    (Eventually.of_forall hb) ((hs.norm.mul_const M).const_mul ‖c‖)
    (Eventually.of_forall fun x y _ => hd y x)).2

theorem energy_via_first (h : Complete α J) (b z : ℝ) :
    HasDerivAt (fun y => Gibbs.Bond.pressure y (Real.cos (π * α)) z) (-enE J α b z) b := by
  have key := (first_integral h b z).sub ((hasDerivAt_id' b).mul_const (eStar α))
  rw [one_mul] at key
  rw [enE_eq h.isLen, neg_sub]
  exact key.congr_of_eventuallyEq (Eventually.of_forall fun y =>
    (Bridge.pressure_easyPlane h.pos h.le_half y z).trans (Pr_eq α y z))

#print axioms energy_via_first
end XXZ.AnnalsGibbs.TBA.Plane.Direct
