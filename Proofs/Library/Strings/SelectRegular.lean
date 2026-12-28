import StringsIX.SelectTranslated
import StringsIX.SelectSource
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Local Lᵖ continuity in the finite rapidity variable and the
translation parameter. This part assumes local Lᵖ membership of
the untranslated logarithm on the covering plane. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set
open scoped Topology
set_option maxHeartbeats 1750000

open Complex Metric
open scoped ENNReal
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {R : ℝ}

theorem window_finite (R : ℝ) : IsFiniteMeasure (window R) :=
  isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne

def Represents (R : ℝ) (K : ℂ → Point → ℝ) (F : ℂ → OnePoint ℂ → Lp ℝ p (window R)) : Prop :=
  ∀ a z, ⇑(F a z) =ᵐ[window R] fun w => K (w+a) (chart z)

theorem continuous_rapidity {K : ℂ → Point → ℝ} {F : ℂ → OnePoint ℂ → Lp ℝ p (window R)}
    (h : Represents R K F) (hp : p ≠ ∞)
    {k c : ℂ → ℝ} (hk : ∀ S, MemLp k p (window S)) (hc : Continuous c)
    (π : ℂ → ℂ) (he : ∀ w u, K w (Sum.inl (π u)) = k (w-u) - c u) :
    Continuous (fun q : ℂ × ℂ => F q.1 (π q.2)) := by
  have : IsFiniteMeasure (window R) := window_finite R
  obtain ⟨H,hH,hv⟩ := local_translation hp hk R
  have ht : (fun q : ℂ × ℂ => F q.1 (π q.2)) = fun q : ℂ × ℂ =>
      H (q.2-q.1) - Lp.const p (window R) (c q.2) := by
    ext1 q
    apply Lp.ext
    refine (h q.1 (π q.2)).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_sub _ _).symm
    refine EventuallyEq.trans ?_ ((hv _).sub (Lp.coeFn_const p (window R) _)).symm
    filter_upwards with w
    change K (w+q.1) (Sum.inl (π q.2)) = k (w-(q.2-q.1)) - c q.2
    rw [he,show w-(q.2-q.1) = w+q.1-q.2 by abel]
  rw [ht]
  exact (hH.comp (continuous_snd.sub continuous_fst)).sub
    ((Lp.constL p (window R) ℝ).continuous.comp (hc.comp continuous_snd))

theorem continuous_finite_point {E : Type} [TopologicalSpace E]
    {F : ℂ → OnePoint ℂ → E} {a z : ℂ}
    (h : ContinuousAt (fun q : ℂ × ℂ => F q.1 q.2) (a,z)) :
    ContinuousAt (Function.uncurry F) (a,(z : OnePoint ℂ)) := by
  have e : Topology.IsOpenEmbedding
      (Prod.map (id : ℂ → ℂ) ((↑) : ℂ → OnePoint ℂ)) :=
    Topology.IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
  exact (e.continuousAt_iff (g := Function.uncurry F) (x := (a,z))).mp h

theorem continuous_exponential_point {E : Type} [TopologicalSpace E]
    {F : ℂ → OnePoint ℂ → E} {a z : ℂ} (hz : z ≠ 0)
    (P Q : ℂ → ℂ) (hq : Continuous Q) (hi : ∀ u, P (Q u) = u)
    (h : Continuous (fun q : ℂ × ℂ => F q.1 (exp (P q.2)))) :
    ContinuousAt (Function.uncurry F) (a,(z : OnePoint ℂ)) := by
  apply continuous_finite_point
  let u := fun t : ℂ × ℂ => Q (log (t.2/z) + log z)
  have hu : ContinuousAt u (a,z) := by
    apply hq.continuousAt.comp
    refine ContinuousAt.add (ContinuousAt.clog (continuous_snd.continuousAt.div_const z) ?_)
      continuousAt_const
    simp [div_self hz]
  have hh := h.continuousAt.comp (continuous_fst.continuousAt.prodMk hu)
  apply hh.congr
  filter_upwards [continuous_snd.continuousAt.eventually_ne (x := (a,z)) hz] with t ht
  have ht' : t.2 ≠ 0 := ht
  change F t.1 (exp (P (u t))) = F t.1 t.2
  rw [show exp (P (u t)) = t.2 by
    rw [show u t = Q (log (t.2/z)+log z) from rfl,hi,exp_add,exp_log (div_ne_zero ht' hz),
      exp_log hz,div_mul_cancel₀ _ hz]]

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.window_finite
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.continuous_rapidity
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.continuous_finite_point
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.continuous_exponential_point
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
