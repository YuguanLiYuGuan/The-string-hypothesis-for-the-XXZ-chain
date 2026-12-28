import StringsIX.SelectProjection

/-! The projection identifies precisely the prescribed periods.
For an open polynomial the entire fiber in rapidity coordinates
consists of the chosen point and its reflection modulo these periods. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

theorem project_eq (p : ℂ → ℂ) (u v : ℂ) :
    project p u = project p v ↔ exp (p u) = exp (p v) :=
  ⟨Sum.inl.inj,congrArg Sum.inl⟩

theorem hyperbolic_period (u v : ℂ) :
    project id u = project id v ↔ ∃ n : ℤ, u = v + n*(2*Real.pi*I) :=
  (project_eq id _ _).trans exp_eq_exp_iff_exists_int

theorem circular_period (u v : ℂ) :
    project unwind u = project unwind v ↔ ∃ n : ℤ, u = v + n*(2*Real.pi) := by
  rw [project_eq,exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨-n,?_⟩
    have he := congrArg (fun z : ℂ => z*I) hn
    change unwind u * I = (unwind v + n*(2*Real.pi*I)) * I at he
    rw [mul_unwind,add_mul,mul_unwind,mul_assoc (n:ℂ),mul_assoc (2*Real.pi:ℂ),
      I_mul_I,mul_neg_one] at he
    rw [he,Int.cast_neg]
    ring
  rintro ⟨n,rfl⟩
  refine ⟨-n,?_⟩
  rw [unwind,unwind,Int.cast_neg]
  ring

theorem Lifts.fiber {F : ℂ → ℂ} (h : Lifts F) (π : ℂ → Point)
    (hz : ∀ u v, F (u-v) = 0 ↔ π u = π v) (u v : ℂ) :
    F u ^ 2 = F v ^ 2 ↔ π u = π v ∨ π u = π (-v) := by
  rw [← sub_eq_zero,h.pair,mul_eq_zero,hz,← hz u (-v),sub_neg_eq_add]

theorem hyperbolic_difference (u v : ℂ) :
    hyperbolic (u-v) = 0 ↔ project id u = project id v := by
  rw [project_eq,id_eq,id_eq,hyperbolic]
  conv_rhs => rw [← sub_eq_zero,difference]
  exact (mul_eq_zero.trans (or_iff_right (mul_ne_zero two_ne_zero (exp_ne_zero _)))).symm

theorem circular_difference (u v : ℂ) :
    circular (u-v) = 0 ↔ project unwind u = project unwind v := by
  have hh := hyperbolic_difference (unwind u) (unwind v)
  have hc : (u-v)/2 = (unwind u-unwind v)/2 * I := by
    rw [div_mul_eq_mul_div,sub_mul,mul_unwind,mul_unwind]
  rw [circular,hc,sin_mul_I,mul_eq_zero,or_iff_left I_ne_zero]
  exact hh

theorem hyperbolic_fiber (u v : ℂ) :
    hyperbolic u ^ 2 = hyperbolic v ^ 2 ↔
      project id u = project id v ∨ project id u = project id (-v) :=
  hyperbolic_lifts.fiber _ hyperbolic_difference u v

theorem circular_fiber (u v : ℂ) :
    circular u ^ 2 = circular v ^ 2 ↔
      project unwind u = project unwind v ∨ project unwind u = project unwind (-v) :=
  circular_lifts.fiber _ circular_difference u v

theorem plane_fiber (u v : ℂ) :
    plane u ^ 2 = plane v ^ 2 ↔ u = v ∨ u = -v := by
  rw [← sub_eq_zero,plane_lifts.pair]
  simp [plane,sub_eq_zero,add_eq_zero_iff_eq_neg]

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.hyperbolic_period
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.circular_period
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.hyperbolic_fiber
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.circular_fiber
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.plane_fiber
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
