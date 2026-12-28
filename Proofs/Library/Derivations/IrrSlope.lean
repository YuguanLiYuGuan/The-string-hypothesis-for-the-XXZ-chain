import AFOIrrMass
import AFOIrrThermo
import Bridge.Uncond
import StringsIX.ThermoSmooth

/-! Steps 3 and 4. Identify the pressure by continuity and the rational
formula. Two-sided difference quotients identify the two derivatives from
the independently established mass and energy limits. -/
noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal NNReal Classical
namespace XXZ.AnnalsGibbs.TBA.Plane

namespace IrrCompact

variable {α : ℝ} {a : ℕ → ℝ}

theorem physical_pressure (hL : IsLen α ⊤) (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2)
    (hq : ∀ n, ¬ Irrational (a n)) (ha : Tendsto a atTop (𝓝 α)) (b z : ℝ) :
    Gibbs.Bond.pressure b (Real.cos (π * α)) z = Pr α b z := by
  have hfin (n : ℕ) : Chain.press (Real.cos (π * a n)) b z = Pr (a n) b z := by
    obtain ⟨J,hJ⟩ := ENat.ne_top_iff_exists.mp
      (mt (len_eq_top_iff (ha0 n) (ha2 n)).mp (hq n))
    have hN := isLen_len (ha0 n) (ha2 n)
    rw [← hJ] at hN
    exact Bridge.press_rational hN.complete (Bridge.pressure_analytic _ z) b
  have hcos := (Real.continuous_cos.tendsto _).comp (ha.const_mul π)
  have hδ := ((hcos.sub_const (Real.cos (π * α))).abs).const_mul |b|
  rw [sub_self, abs_zero, mul_zero] at hδ
  have ht : Tendsto (fun n => Chain.press (Real.cos (π * a n)) b z)
      atTop (𝓝 (Chain.press (Real.cos (π * α)) b z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => Chain.press_lip _ _ _ _) hδ
  rw [← Bridge.press_eq]
  exact tendsto_nhds_unique ht ((pressure_limit hL ha0 ha2 ha b z).congr fun n => (hfin n).symm)

theorem physical_derivatives (hL : IsLen α ⊤) (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2)
    (hq : ∀ n, ¬ Irrational (a n)) (ha : Tendsto a atTop (𝓝 α)) (b : ℝ) {z : ℝ} (hz : z ≤ 0) :
    HasDerivAt (Gibbs.Bond.pressure b (Real.cos (π * α))) (nuE ⊤ α b z - 1/2) z ∧
    HasDerivAt (fun t => Gibbs.Bond.pressure t (Real.cos (π * α)) z) (-enE ⊤ α b z) b := by
  have hpress := physical_pressure hL ha0 ha2 hq ha
  have dz := (Gibbs.Bond.pressure_diff b (Real.cos (π * α)) z).hasDerivAt
  have db : DifferentiableAt ℝ (fun t => Gibbs.Bond.pressure t (Real.cos (π * α)) z) b := by
    simpa only [Bridge.press_eq] using
      (Bridge.pressure_analytic (Real.cos (π * α)) z b (mem_univ b)).differentiableAt
  constructor
  · have ht : Tendsto (fun n => nuE (len (a n)) (a n) b z - 1/2) atTop
        (𝓝 (deriv (Gibbs.Bond.pressure b (Real.cos (π * α))) z)) := by
      refine tendsto_slope (F := fun n y => Pr (a n) b y) (x := fun _ => z)
        (fun δ => ?_) (.of_forall fun n y => ?_) dz
      · rw [hpress]
        exact pressure_limit hL ha0 ha2 ha b _
      · have h := Pr_tangent (ha0 n) (ha2 n) b z b y
        rw [Pz, ite_eq_left hz, sub_self, zero_mul, add_zero] at h
        exact h
    exact dz.congr_deriv (tendsto_nhds_unique ht ((mass_limit hL ha0 ha2 ha b hz).sub_const _))
  · have ht : Tendsto (fun n => -enE (len (a n)) (a n) b z) atTop
        (𝓝 (deriv (fun t => Gibbs.Bond.pressure t (Real.cos (π * α)) z) b)) := by
      refine tendsto_slope (F := fun n t => Pr (a n) t z) (x := fun _ => b)
        (fun δ => ?_) (.of_forall fun n y => ?_) db.hasDerivAt
      · rw [hpress]
        exact pressure_limit hL ha0 ha2 ha _ z
      · have h := Pr_tangent (ha0 n) (ha2 n) b z y z
        rw [sub_self, zero_mul, add_zero] at h
        exact h
    exact db.hasDerivAt.congr_deriv (tendsto_nhds_unique ht (energy_limit hL ha0 ha2 ha b z).neg)

#print axioms physical_pressure
#print axioms physical_derivatives
end IrrCompact
end XXZ.AnnalsGibbs.TBA.Plane
end
