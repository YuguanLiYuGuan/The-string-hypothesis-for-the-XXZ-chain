import StringsIX.SelectSamples
import StringsIX.SelectSums
import Mathlib.MeasureTheory.Topology

/-! One common null set suffices for the zeros of the chosen Baxter
polynomials, for all lengths, all lines and all integer translates.
The assertion applies to area measure, or to any measure on the
complex plane giving zero measure to singletons. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

open MeasureTheory
open Step61.Site.Fusion.Spin.MetricForm.Line
variable {per : Bool} {L M : ℕ} {t b d : ℝ} {B : Frame L M}
  {τ : Values L M} {q : Coeff L M}

theorem polynomial_entire (per : Bool) (t b d : ℝ)
    (τ : Values L M) (q : Coeff L M) (i : Sector L M) (w : ℂ) :
    AnalyticAt ℂ (polynomial per L M t b d τ q i) w := by
  cases per
  · change AnalyticAt ℂ (fun z => ∑ j : Fin (M+1), (sinh (z/2)^2)^j.val * q i j) w
    apply Finset.analyticAt_fun_sum
    intro j _
    fun_prop
  · change AnalyticAt ℂ (fun z => ∑ j : Fin (M+1),
      sinh (z/2)^j.val * cosh (z/2)^(M-j.val) * q i j) w
    apply Finset.analyticAt_fun_sum
    intro j _
    fun_prop

variable (μ : Measure ℂ) [NullSingletonClass μ]

theorem ae_shift_of_entire {Q : ℂ → ℂ} (heQ : ∀ z, AnalyticAt ℂ Q z)
    (hQ : Q ≠ 0) (u : ℂ) : ∀ᵐ z ∂μ, Q (z + u) ≠ 0 := by
  have ha : AnalyticOnNhd ℂ (fun z => Q (z + u)) Set.univ :=
    fun z _ => (heQ _).comp (analyticAt_id.add analyticAt_const)
  have hn : ¬ Set.EqOn (fun z => Q (z + u)) 0 Set.univ := by
    intro he
    apply hQ
    funext z
    have hz := he (Set.mem_univ (z-u))
    simp only [sub_add_cancel,Pi.zero_apply] at hz
    exact hz
  have hg : ae μ ≤ codiscreteWithin (Set.univ : Set ℂ) := by
    simpa using (ae_restrict_le_codiscreteWithin (μ:=μ) MeasurableSet.univ)
  exact ((ha.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ).resolve_left hn).filter_mono hg

theorem Fixed.ae_shift (h : Fixed per L M t b d B τ q) (i : Sector L M) (u : ℂ) :
    ∀ᵐ z ∂μ, polynomial per L M t b d τ q i (z + u) ≠ 0 :=
  ae_shift_of_entire μ (polynomial_entire per t b d τ q i) (h i).2.1 u

variable {m : ℕ → ℕ} {W : ∀ n, Frame n (m n)} {f : Ends.Values m}
  {c : ∀ n, Coeff n (m n)}

theorem ae_grid (t : ℝ) (F : ∀ n, Sector n (m n) → ℂ → ℂ)
    (he : ∀ n i z, AnalyticAt ℂ (F n i) z) (hn : ∀ n i, F n i ≠ 0) :
    ∀ᵐ ζ ∂μ, ∀ n i N j,
      (Twisted.grid t).sample (F n i) (Twisted.start N t ζ) j ≠ 0 := by
  have ha : ∀ᵐ ζ ∂μ, ∀ n i (j : ℤ), F n i (ζ + j*(I*t)) ≠ 0 :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      ae_shift_of_entire μ (he n i) (hn n i) _
  filter_upwards [ha] with ζ hz n i N j
  have hw : 2*(Twisted.grid t).u (Twisted.start N t ζ) j - (Twisted.grid t).η =
      ζ + ((2*(j:ℤ) - N - 3 : ℤ):ℂ)*(I*t) := by
    simp [Twisted.start,Ends.u,Ends.η,Twisted.grid,anisotropy]
    ring
  rw [Ends.sample,hw]
  exact hz n i _

theorem ae_nonzero (h : ∀ n, Fixed per n (m n) t b d (W n) (f n) (c n)) :
    ∀ᵐ ζ ∂μ, ∀ n i (j : ℤ),
      polynomial per n (m n) t b d (f n) (c n) i (ζ + j*(I*t)) ≠ 0 := by
  exact ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    (h n).ae_shift μ i _

theorem ae_samples (h : ∀ n, Fixed per n (m n) t b d (W n) (f n) (c n)) :
    ∀ᵐ ζ ∂μ, ∀ n i N j,
      (Twisted.grid t).sample (polynomial per n (m n) t b d (f n) (c n) i)
        (Twisted.start N t ζ) j ≠ 0 :=
  ae_grid μ t (fun n => polynomial per n (m n) t b d (f n) (c n))
    (fun n i => polynomial_entire per t b d (f n) (c n) i) (fun n i => (h n i).2.1)

theorem ae_periodic_sums (h : ∀ n, Fixed true n (m n) t b d (W n) (f n) (c n)) :
    ∀ᵐ ζ ∂μ, ζ.re ≠ 0 → ∀ n i M,
      PeriodicSums t b d (W n) (f n) (c n) i M (Twisted.start M t ζ) := by
  filter_upwards [ae_samples μ h] with ζ hz hr n i M
  have hv : (Twisted.start M t ζ).re ≠ 0 := by simp [Twisted.start,anisotropy,hr]
  exact (h n).periodic_at i M hv fun j _ => hz n i M j

theorem ae_open_sums (h : ∀ n, Fixed false n (m n) t b d (W n) (f n) (c n)) :
    ∀ᵐ ζ ∂μ, ζ.re ≠ 0 → ∀ n i M,
      OpenSums t b d (W n) (f n) (c n) i M (Twisted.start M t ζ) := by
  filter_upwards [ae_samples μ h] with ζ hz hr n i M
  have hv : (Twisted.start M t ζ).re ≠ 0 := by simp [Twisted.start,anisotropy,hr]
  exact (h n).open_at i M hv fun j _ => hz n i M j

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.ae_shift_of_entire
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.ae_grid
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.ae_periodic_sums
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.ae_open_sums
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.polynomial_entire
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Fixed.ae_shift
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.ae_nonzero
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.ae_samples
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
