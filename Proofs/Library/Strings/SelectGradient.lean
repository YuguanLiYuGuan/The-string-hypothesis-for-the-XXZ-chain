import StringsIX.SelectDirection
import StringsIX.SelectRatios
import StringsIX.SelectNorm

/-! Integral convergence for each directional derivative kernel,
including the coordinate directions. These statements concern the
integrals. They do not identify weak derivatives distributionally. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set
open scoped Topology
set_option maxHeartbeats 1750000

open Complex Metric
open scoped ENNReal
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {R : ℝ}

theorem differential_lp (hq : p < 2) (v : ℂ) {P Q : ℂ → ℂ} {e : ℂ}
    (he : e ≠ 0) (h : ∀ z, P z = z*e) (hQ : Continuous Q) (hi : ∀ z, P (Q z) = z) :
    ContinuousKernel p (differential P v) := by
  intro R
  have hp := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  have hP : Continuous P := by rw [funext h]; fun_prop
  let k := fun w => (exp (P w) * P v / (exp (P w) - 1)).re
  have hk : ∀ S, MemLp k p (window S) :=
    (exponential_simple he h).ratio_mem (g:=fun w => exp (P w) * P v) (by fun_prop) (by fun_prop) hp hq
  have hs : ∀ w u, P (w-u) = P w-P u := by simp [h,sub_mul]
  have hv (w u : ℂ) : differential P v w (Sum.inl (exp (P u))) =
      k (w-u) - (P v).re/2 := differential_project hs v w u
  have cover (z : OnePoint ℂ) : RegularAt (differential P v) z ∨
      ∃ u, z = (exp (P u) : OnePoint ℂ) := by
    induction z using OnePoint.rec with
    | infty => exact Or.inl (differential_infinity hP v)
    | coe z =>
      by_cases hz : z = 0
      · subst z
        exact Or.inl (differential_origin hP v)
      exact Or.inr ⟨Q (log z),by rw [hi,exp_log hz]⟩
  obtain ⟨F,hF⟩ := regular_cover (K:=differential P v) (c:=fun _ => (P v).re/2) hk
    (fun u => exp (P u)) hv cover R
  have ht := continuous_rapidity hF (hq.trans (by simp)).ne hk
    (continuous_const (y:=(P v).re/2)) (fun u => exp (P u)) hv
  refine ⟨F,hF,continuous_iff_continuousAt.mpr ?_⟩
  rintro ⟨a,z⟩
  induction z using OnePoint.rec with
  | infty => exact (differential_infinity hP v).continuous hF a
  | coe z =>
    by_cases hz : z = 0
    · subst z
      exact (differential_origin hP v).continuous hF a
    exact continuous_exponential_point hz P Q hQ hi ht

theorem hyperbolic_differential (hq : p < 2) (v : ℂ) :
    ContinuousKernel p (differential id v) :=
  differential_lp hq v one_ne_zero (by simp) continuous_id (fun _ => rfl)

theorem sine_differential (hq : p < 2) (v : ℂ) :
    ContinuousKernel p (differential unwind v) :=
  differential_lp hq v (neg_ne_zero.mpr I_ne_zero) (by simp [unwind])
    (show Continuous (fun z : ℂ => z*I) by fun_prop) unwind_mul

theorem rational_differential (hq : p < 2) (v : ℂ) :
    ContinuousKernel p (planeDifferential v) := by
  intro R
  have hp := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  have hk := identity_simple.ratio_mem continuous_id (continuous_const (y:=v)) hp hq
  have hv (w u : ℂ) : planeDifferential v w (Sum.inl (id u)) = (v/id (w-u)).re - 0 := by
    rw [sub_zero]
    rfl
  have cover (z : OnePoint ℂ) : RegularAt (planeDifferential v) z ∨
      ∃ u : ℂ, z = (id u : OnePoint ℂ) := by
    induction z using OnePoint.rec with
    | infty => exact Or.inl (planeDifferential_infinity v)
    | coe z => exact Or.inr ⟨z,rfl⟩
  obtain ⟨F,hF⟩ := regular_cover (K:=planeDifferential v) (c:=fun _ => 0) hk id hv cover R
  have ht := continuous_rapidity hF (hq.trans (by simp)).ne hk
    (continuous_const (y:=(0:ℝ))) id hv
  refine ⟨F,hF,continuous_iff_continuousAt.mpr ?_⟩
  rintro ⟨a,z⟩
  induction z using OnePoint.rec with
  | infty => exact (planeDifferential_infinity v).continuous hF a
  | coe z => exact continuous_finite_point ht.continuousAt

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.differential_lp
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.hyperbolic_differential
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.sine_differential
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.rational_differential
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
