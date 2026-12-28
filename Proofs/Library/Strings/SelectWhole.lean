import StringsIX.SelectRegular
import StringsIX.SelectEndpoint
import StringsIX.SelectUniform

/-! Reduce the scalar kernel regularity on the sphere to local Lᵖ
integrability of the untranslated logarithm on the plane. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set
open scoped Topology
set_option maxHeartbeats 1750000

open Complex Metric
open scoped ENNReal
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {R : ℝ}

variable {K : ℂ → Point → ℝ} {k c : ℂ → ℝ} {z : OnePoint ℂ}

def ContinuousKernel (p : ℝ≥0∞) [Fact (1 ≤ p)] (K : ℂ → Point → ℝ) : Prop :=
  ∀ R : ℝ, ∃ F : ℂ → OnePoint ℂ → Lp ℝ p (window R),
    Represents R K F ∧ Continuous (Function.uncurry F)

omit [Fact (1 ≤ p)] in
theorem RegularAt.mem (h : RegularAt K z) (p : ℝ≥0∞) (R : ℝ) (a : ℂ) :
    MemLp (fun w => K (w+a) (chart z)) p (window R) := by
  have : IsFiniteMeasure (window R) := window_finite R
  have hc : Continuous (fun w => K (w+a) (chart z)) := by
    apply continuous_iff_continuousAt.mpr
    intro w
    exact (h (w+a)).comp (x:=w) (f:=fun y : ℂ => (z,y+a))
      (continuousAt_const.prodMk (continuousAt_id.add continuousAt_const))
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable C <|
    (ae_restrict_mem measurableSet_closedBall).mono fun x hx => hC x hx

theorem RegularAt.continuous {F : ℂ → OnePoint ℂ → Lp ℝ p (window R)}
    (h : RegularAt K z) (he : Represents R K F) (a : ℂ) :
    ContinuousAt (Function.uncurry F) (a,z) := by
  refine uniform_window (G := fun q : ℂ × OnePoint ℂ => fun w => K (w+q.1) (chart q.2))
    (fun q => he _ _) (fun w => ?_)
  exact (h (w+a)).comp (x:=((a,z),w))
    (f := fun t : (ℂ × OnePoint ℂ) × ℂ => (t.1.2,t.2+t.1.1)) (by fun_prop)

omit [Fact (1 ≤ p)] in
theorem regular_cover (hk : ∀ S, MemLp k p (window S)) (π : ℂ → ℂ)
    (he : ∀ w u, K w (Sum.inl (π u)) = k (w-u) - c u)
    (cover : ∀ z : OnePoint ℂ, RegularAt K z ∨ ∃ u, z = (π u : OnePoint ℂ))
    (R : ℝ) : ∃ F : ℂ → OnePoint ℂ → Lp ℝ p (window R), Represents R K F := by
  have : IsFiniteMeasure (window R) := window_finite R
  have hm (a : ℂ) (z : OnePoint ℂ) : MemLp (fun w => K (w+a) (chart z)) p (window R) := by
    rcases cover z with hz | ⟨u,rfl⟩
    · exact hz.mem _ _ _
    have ht : (fun w => K (w+a) (chart (π u))) =
        (fun w => k (w-(u-a))) - (fun _ => c u) := by
      funext w
      change K (w+a) (Sum.inl (π u)) = k (w-(u-a)) - c u
      rw [he,show w-(u-a) = w+a-u by abel]
    rw [ht]
    exact (mem_shift hk R (u-a)).sub (memLp_const _)
  exact ⟨fun a z => (hm a z).toLp _,fun a z => (hm a z).coeFn_toLp⟩

theorem projected_continuity (hp : p ≠ ∞) (hk : ∀ S, MemLp k p (window S))
    (hc : Continuous c) (P Q : ℂ → ℂ) (hP : Continuous P)
    (hQ : Continuous Q) (hi : ∀ u, P (Q u) = u)
    (he : ∀ w u, projectedKernel P w (project P u) = k (w-u) - c u) :
    ContinuousKernel p (projectedKernel P) := by
  intro R
  have cover (z : OnePoint ℂ) : RegularAt (projectedKernel P) z ∨
      ∃ u, z = (exp (P u) : OnePoint ℂ) := by
    induction z using OnePoint.rec with
    | infty => exact Or.inl (regular_infinity hP)
    | coe z =>
      by_cases hz : z = 0
      · subst z
        exact Or.inl (regular_origin hP)
      exact Or.inr ⟨Q (log z),by rw [hi,exp_log hz]⟩
  obtain ⟨F,hF⟩ := regular_cover (K:=projectedKernel P) (c:=c) hk (fun u => exp (P u)) he cover R
  have ht := continuous_rapidity hF hp hk hc (fun u => exp (P u)) he
  refine ⟨F,hF,continuous_iff_continuousAt.mpr ?_⟩
  rintro ⟨a,z⟩
  induction z using OnePoint.rec with
  | infty => exact (regular_infinity hP).continuous hF a
  | coe z =>
    by_cases hz : z = 0
    · subst z
      exact (regular_origin hP).continuous hF a
    exact continuous_exponential_point hz P Q hQ hi ht

theorem plane_continuity (hp : p ≠ ∞)
    (hk : ∀ S, MemLp (fun z => Real.log ‖plane z‖) p (window S)) :
    ContinuousKernel p planeKernel := by
  intro R
  have he (w u : ℂ) : planeKernel w (Sum.inl (id u)) = Real.log ‖plane (w-u)‖ - planeSource u := rfl
  have cover (z : OnePoint ℂ) : RegularAt planeKernel z ∨ ∃ u : ℂ, z = (id u : OnePoint ℂ) := by
    induction z using OnePoint.rec with
    | infty => exact Or.inl regular_plane
    | coe z => exact Or.inr ⟨z,rfl⟩
  obtain ⟨F,hF⟩ := regular_cover (K:=planeKernel) (c:=planeSource) hk id he cover R
  have hc : Continuous planeSource := by
    unfold planeSource
    apply Continuous.log (by fun_prop)
    intro u
    positivity
  have ht := continuous_rapidity hF hp hk hc id he
  refine ⟨F,hF,continuous_iff_continuousAt.mpr ?_⟩
  rintro ⟨a,z⟩
  induction z using OnePoint.rec with
  | infty => exact regular_plane.continuous hF a
  | coe z => exact continuous_finite_point ht.continuousAt

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.RegularAt.mem
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.RegularAt.continuous
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.regular_cover
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.projected_continuity
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.plane_continuity
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
