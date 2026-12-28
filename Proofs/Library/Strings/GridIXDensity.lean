import StringsIX.GridIXCount
import StringsIX.GridIXNormal
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Density of available positions. The endpoint contribution is bounded
uniformly by one before dividing by n. The dominated convergence theorem
requires only almost everywhere convergence of the normal derivatives. -/
noncomputable section
namespace XXZ.StringsIX.GridIX
open Set Filter Metric Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000


open MeasureTheory
variable {P : ℂ → ℂ} {U : Set ℂ} {b M E R n σ : ℝ} {z w : ℂ} {x y : ℝ}
variable {a d : ℝ}

def rate (P : ℂ → ℂ) (x : ℝ) : ℝ := (deriv P x).re

theorem Bounds.rate_continuous (h : Bounds P U b M) (hi : Slice U a d) :
    ContinuousOn (rate P) (Icc a d) :=
  Complex.continuous_re.comp_continuousOn (h.hol.deriv.continuousOn.comp
    Complex.continuous_ofReal.continuousOn hi)

theorem Bounds.integral_rate (h : Bounds P U b M) (had : a ≤ d) (hi : Slice U a d) :
    (∫ x in a..d, rate P x) = (P d).re - (P a).re := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x : ℝ => (P x).re) ?_
    ((h.rate_continuous hi).intervalIntegrable_of_Icc had)
  rw [uIcc_of_le had]
  exact fun _ hx => (h.hol _ (hi _ hx)).differentiableAt.hasDerivAt.real_of_complex

variable {F : ℕ → ℂ → ℂ} {L : ℕ → ℝ} {T : ℝ → ℝ}

structure Regular (F : ℕ → ℂ → ℂ) (L : ℕ → ℝ) (U : Set ℂ) (b M a d : ℝ) : Prop where
  order : a ≤ d
  slice : Slice U a d
  grow : Tendsto L atTop atTop
  bounds : ∀ᶠ i in atTop, Bounds (F i) U b M

def Density (F : ℕ → ℂ → ℂ) (a d : ℝ) (T : ℝ → ℝ) :=
  ∀ᵐ x ∂volume, x ∈ Ioc a d → Tendsto (fun i => rate (F i) x) atTop (𝓝 (T x))

theorem Regular.density (h : Regular F L U b M a d) (hσ : σ = 1 ∨ σ = -1)
    (ht : ∀ᵐ x ∂volume, x ∈ Ioc a d →
      Tendsto (fun i => normal (F i) σ (L i) x) atTop (𝓝 (-2*σ*T x))) :
    Density F a d T := by
  filter_upwards [ht] with x hx hi
  apply derivative_tendsto _ (h.grow.eventually_gt_atTop 0) hσ (hx hi)
  filter_upwards [h.bounds] with i hh
  exact (hh.hol _ (h.slice _ (Ioc_subset_Icc_self hi))).differentiableAt

theorem Regular.rate_bound (h : Regular F L U b M a d) :
    ∀ᶠ i in atTop, ∀ x ∈ Ioc a d, rate (F i) x ∈ Icc b M := by
  filter_upwards [h.bounds] with i hi x hx
  have hx' := h.slice _ (Ioc_subset_Icc_self hx)
  exact ⟨hi.low _ hx',(Complex.re_le_norm _).trans (hi.high _ hx')⟩

theorem Regular.rate_meas (h : Regular F L U b M a d) :
    ∀ᶠ i in atTop, AEStronglyMeasurable (rate (F i)) (volume.restrict (Ioc a d)) := by
  filter_upwards [h.bounds] with i hi
  exact ((hi.rate_continuous h.slice).mono Ioc_subset_Icc_self).aestronglyMeasurable
    measurableSet_Ioc

theorem Density.ae (ht : Density F a d T) :
    ∀ᵐ x ∂volume.restrict (Ioc a d), Tendsto (fun i => rate (F i) x) atTop (𝓝 (T x)) :=
  (ae_restrict_iff' measurableSet_Ioc).mpr ht

theorem Regular.limits (h : Regular F L U b M a d) (ht : Density F a d T) :
    ∀ᵐ x ∂volume.restrict (Ioc a d), 0 ≤ T x ∧ T x ∈ Icc b M := by
  obtain ⟨_,hp⟩ := h.bounds.exists
  filter_upwards [ht.ae,ae_restrict_mem measurableSet_Ioc] with x hx hi
  have hh := h.rate_bound.mono fun _ h' => h' x hi
  have he := isClosed_Icc.mem_of_tendsto hx hh
  exact ⟨hp.pos.le.trans he.1,he⟩

theorem Regular.integrable (h : Regular F L U b M a d) (ht : Density F a d T) :
    IntegrableOn T (Ioc a d) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp h.rate_meas
  have hs : Tendsto (fun i : ℕ => i+k) atTop atTop := tendsto_add_atTop_nat k
  have hm := aestronglyMeasurable_of_tendsto_ae atTop (f:=fun i => rate (F (i+k)))
    (g:=T) (μ:=volume.restrict (Ioc a d)) (fun i => hk _ (Nat.le_add_left _ _))
    (ht.ae.mono fun _ hx => hx.comp hs)
  refine (integrableOn_const (s:=Ioc a d) (μ:=volume) (C:=M)
    measure_Ioc_lt_top.ne).mono' hm ?_
  filter_upwards [h.limits ht] with x hx
  exact (Real.norm_of_nonneg hx.1).le.trans hx.2.2

theorem Regular.increment (h : Regular F L U b M a d) (ht : Density F a d T) :
    Tendsto (fun i => (F i d).re - (F i a).re) atTop (𝓝 (∫ x in Ioc a d, T x)) := by
  have hb : ∀ᶠ i in atTop, ∀ᵐ x ∂volume.restrict (Ioc a d), ‖rate (F i) x‖ ≤ M := by
    filter_upwards [h.bounds] with i hi
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hi.high _ (h.slice _ (Ioc_subset_Icc_self hx)))
  have hh := tendsto_integral_filter_of_dominated_convergence
    (fun _ => M) h.rate_meas hb (integrableOn_const measure_Ioc_lt_top.ne) ht.ae
  apply hh.congr'
  filter_upwards [h.bounds] with i hi
  simpa only [intervalIntegral.integral_of_le h.order] using hi.integral_rate h.order h.slice

theorem Regular.count_tendsto (h : Regular F L U b M a d) (ht : Density F a d T) :
    Tendsto (fun i => ((positions (F i) (L i) a d).ncard:ℝ) / L i) atTop
      (𝓝 (∫ x in Ioc a d, T x)) := by
  have herr : Tendsto (fun i => ((positions (F i) (L i) a d).ncard:ℝ) / L i -
      ((F i d).re - (F i a).re)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
      (tendsto_const_nhds.div_atTop (a:=(1:ℝ)) h.grow)
    filter_upwards [h.bounds,h.grow.eventually_gt_atTop 0] with i hi hn
    exact hi.error hn h.order h.slice
  simpa only [sub_add_cancel,zero_add] using herr.add (h.increment ht)

#print axioms XXZ.StringsIX.GridIX.Bounds.rate_continuous
#print axioms XXZ.StringsIX.GridIX.Bounds.integral_rate
#print axioms XXZ.StringsIX.GridIX.Regular.density
#print axioms XXZ.StringsIX.GridIX.Regular.rate_bound
#print axioms XXZ.StringsIX.GridIX.Regular.rate_meas
#print axioms XXZ.StringsIX.GridIX.Density.ae
#print axioms XXZ.StringsIX.GridIX.Regular.limits
#print axioms XXZ.StringsIX.GridIX.Regular.integrable
#print axioms XXZ.StringsIX.GridIX.Regular.increment
#print axioms XXZ.StringsIX.GridIX.Regular.count_tendsto
end XXZ.StringsIX.GridIX
end
