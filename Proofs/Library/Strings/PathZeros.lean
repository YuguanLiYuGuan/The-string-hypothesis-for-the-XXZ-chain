import StringsIX.PathTable
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Compactness.Lindelof

/-! All shifts and all points on an arbitrary path share one null
set of exceptional horizontal coordinates. The sector table and
the nonzero Baxter polynomials were fixed before choosing the path. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder.Fusion
open Complex MeasureTheory MeasureTheory.Measure Filter
set_option maxHeartbeats 1050000

theorem countable_horizontal {f : ℂ → ℂ} (ha : ∀ v, AnalyticAt ℂ f v) (hn : f ≠ 0) :
    Set.Countable (Complex.re '' {v | f v = 0}) := by
  have h : AnalyticOnNhd ℂ f Set.univ := fun z _ => ha z
  have he : ∀ᶠ v in codiscreteWithin (Set.univ : Set ℂ), f v ≠ 0 := by
    refine (h.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ).resolve_left ?_
    exact fun hz => hn (funext fun x => hz (Set.mem_univ x))
  have hd := isDiscrete_of_codiscreteWithin (s:={v | f v = 0}) he
  rw [Set.inter_univ] at hd
  exact ((HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hd).image _

variable {μ : Measure ℝ} [NullSingletonClass μ]
  {ν : Measure (AddCircle (2*Real.pi))}

theorem sampled_nonzero (e : Ends) {f : ℂ → ℂ}
    (ha : ∀ v, AnalyticAt ℂ f v) (hn : f ≠ 0) :
    ∀ᵐ z ∂μ.prod ν, ∀ b j, e.sample f (initial e.α z b) j ≠ 0 := by
  have hx : ∀ᵐ x ∂μ, x ∉ Complex.re '' {v | f v = 0} :=
    ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using (countable_horizontal ha hn).measure_zero μ)
  filter_upwards [quasiMeasurePreserving_fst.ae hx] with z hz b j
  intro h
  refine hz ⟨2*e.u (initial e.α z b) j - e.η,h,?_⟩
  simpa [Ends.η,Complex.mul_re,Ends.u_re] using initial_re e.α z b

namespace Table
variable {T : Type} (g : Table) (d : Schedule T) (t₀ : T)
  {e : Ends} {a φ : ℝ}

theorem open_regular (h : g.Open e) :
    ∀ᵐ z ∂μ.prod ν, ∀ t y b j,
      (g.openSystem d t₀ e).q t y (initial e.α z b) j ≠ 0 := by
  let q (y : Sigma Index) :=
    (Q.openEnds y.1 y.2.1.val sinh cosh (g.eigen y.1 y.2) e.η e.plus e.minus).eval
      (g.coeff y.1 y.2)
  have ha (y : Sigma Index) (v : ℂ) : AnalyticAt ℂ (q y) v := by
    change AnalyticAt ℂ (fun w => ∑ j : Fin (y.2.1.val+1),
      (sinh (w/2)^2)^j.val * g.coeff y.1 y.2 j) v
    apply Finset.analyticAt_fun_sum
    intro i _
    fun_prop
  have hh : ∀ᵐ z ∂μ.prod ν, ∀ (y : Sigma Index) b j, e.sample (q y) (initial e.α z b) j ≠ 0 :=
    ae_all_iff.mpr fun y => sampled_nonzero e (ha y) (h y.1 y.2).2.2.1
  exact hh.mono fun _ h' _ => h'

theorem periodic_regular (h : g.Periodic a φ) :
    ∀ᵐ z ∂μ.prod ν, ∀ t y b j,
      (g.periodicSystem d t₀ a φ).q t y (initial a z b) j ≠ 0 := by
  let q (y : Sigma Index) :=
    (Q.periodic y.1 y.2.1.val sinh cosh (g.eigen y.1 y.2) (Twisted.grid a).η (Q.twist φ)).eval
      (g.coeff y.1 y.2)
  have ha (y : Sigma Index) (v : ℂ) : AnalyticAt ℂ (q y) v := by
    change AnalyticAt ℂ (fun w => ∑ j : Fin (y.2.1.val+1),
      sinh (w/2)^j.val * cosh (w/2)^(y.2.1.val-j.val) * g.coeff y.1 y.2 j) v
    apply Finset.analyticAt_fun_sum
    intro i _
    fun_prop
  have hh : ∀ᵐ z ∂μ.prod ν, ∀ (y : Sigma Index) b j,
      (Twisted.grid a).sample (q y) (initial a z b) j ≠ 0 :=
    ae_all_iff.mpr fun y => sampled_nonzero (Twisted.grid a) (ha y) (h y.1 y.2).2.2.1
  exact hh.mono fun _ h' _ => h'

#print axioms XXZ.StringsIX.Segment.Plane.countable_horizontal
#print axioms XXZ.StringsIX.Segment.Plane.Table.open_regular
#print axioms XXZ.StringsIX.Segment.Plane.Table.periodic_regular
end Table
end XXZ.StringsIX.Segment.Plane
end
