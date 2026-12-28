import AnnalsGibbs.ClaudeTBATrunc3
import AnnalsGibbs.ClaudeTBALemma53
import AnnalsGibbs.ClaudeTBASegm
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.CompactOpen

/-!
Truncated potentials (13b_precision.tex:219-227, 242-250).  The kernel 𝓛(w,y) of (5.1) is log|w-w'| plus a harmonic part in a
local coordinate.  Its truncation at the radius r replaces only log|w-w'| by log max(|w-w'|, r), hence it is the mean of 𝓛(·,y)
over the circle of radius r about w.  The truncated kernel is continuous on the plane times the sphere.  This gives three facts
for a finite measure μ: the truncated potential is the circular mean of the potential, weak convergence of the measures implies
uniform convergence of the truncated potentials on compact sets, and the truncated potential changes at most by μ(1) log(r/r')
between two radii.  Together with Jensen's formula they give the comparison `LogKer.compare` of differences of finitely many
translated potentials.  Limits are taken along an arbitrary filter, in particular along the filter `Raw.likely` of the events with
probability tending to one.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Trunc
open Real (circleAverage circleAverage_mono circleAverage_const circleAverage_fun_add circleAverage_mono_on_of_le_circle
  circleAverage_congr_codiscreteWithin circleAverage_fun_sum)
open Seg (lg)
open scoped LogQuad

/-! ### Lower bounds almost everywhere and circular means -/

/-- A property that holds almost everywhere holds almost everywhere on almost every circle about w. -/
theorem ae_circle {P : ℂ → Prop} (h : ∀ᵐ z, P z) (w : ℂ) :
    ∀ᵐ r ∂(volume.restrict (Ioi (0:ℝ))), ∀ᵐ θ ∂(volume.restrict (Ioo (-π) π)), P (circleMap w r θ) := by
  have h1 : ∀ᵐ z : ℂ, P (w + z) := (measurePreserving_add_left volume w).quasiMeasurePreserving.ae h
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  have h2 := Complex.lintegral_comp_polarCoord_symm (N.indicator 1)
  rw [lintegral_indicator_one hNm, hN0] at h2
  have hs : Measurable fun p : ℝ × ℝ => Complex.polarCoord.symm p := by
    have : (fun p : ℝ × ℝ => Complex.polarCoord.symm p) = fun p => (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) :=
      funext fun p => Complex.polarCoord_symm_apply p
    rw [this]; fun_prop
  have h3 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 • N.indicator (1 : ℂ → ENNReal) (Complex.polarCoord.symm p) :=
    (measurable_fst.ennreal_ofReal).mul ((measurable_one.indicator hNm).comp hs)
  rw [lintegral_eq_zero_iff h3] at h2
  have h4 : ∀ᵐ p ∂((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (-π) π))), P (circleMap w p.1 p.2) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have ht : (Ioi (0:ℝ) ×ˢ Ioo (-π) π : Set (ℝ × ℝ)) = polarCoord.target := rfl
    rw [ht]
    filter_upwards [h2, ae_restrict_mem polarCoord.open_target.measurableSet] with p hp hp'
    by_contra hc
    have e1 : w + Complex.polarCoord.symm p = circleMap w p.1 p.2 := by
      rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]; push_cast; ring
    have h5 : Complex.polarCoord.symm p ∈ N := hN (by change ¬ P (w + Complex.polarCoord.symm p); rwa [e1])
    have h6 : ENNReal.ofReal p.1 • N.indicator (1 : ℂ → ENNReal) (Complex.polarCoord.symm p) = 0 := hp
    rw [indicator_of_mem h5, Pi.one_apply, smul_eq_mul, mul_one, ENNReal.ofReal_eq_zero] at h6
    exact absurd h6 (not_le.2 hp'.1)
  exact Measure.ae_ae_of_ae_prod h4

theorem mean_ge {D : ℂ → ℝ} {w : ℂ} {r γ : ℝ} (hi : CircleIntegrable D w r)
    (h : ∀ᵐ θ ∂(volume.restrict (Ioo (-π) π)), γ ≤ D (circleMap w r θ)) : γ ≤ circleAverage D w r := by
  have hper : Function.Periodic (fun θ => D (circleMap w r θ)) (2 * π) := fun θ => by simp only [periodic_circleMap w r θ]
  have h1 : IntervalIntegrable (fun θ => D (circleMap w r θ)) volume (-π) π := hper.intervalIntegrable₀ Real.two_pi_pos.ne' hi _ _
  have h2 : circleAverage D w r = (2 * π)⁻¹ * ∫ θ in (-π)..π, D (circleMap w r θ) := by
    rw [circleAverage, smul_eq_mul]
    have h3 := hper.intervalIntegral_add_eq 0 (-π)
    rw [zero_add, show -π + 2 * π = π by ring] at h3
    rw [h3]
  have hle : -π ≤ π := by linarith [Real.pi_pos]
  rw [h2, intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
  have h4 : IntegrableOn (fun θ => D (circleMap w r θ)) (Ioo (-π) π) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 h1).mono_set Ioo_subset_Ioc_self
  have h3 : ∫ _θ in Ioo (-π) π, γ ≤ ∫ θ in Ioo (-π) π, D (circleMap w r θ) :=
    integral_mono_ae (integrable_const _) h4 h
  rw [setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul] at h3
  have h5 := Real.pi_pos
  rw [inv_mul_eq_div, le_div_iff₀ Real.two_pi_pos]
  linarith

/-! ### Kernels -/

section Kernel
variable {Y : Type*} [MeasurableSpace Y]

/-- V(w) = ∫ 𝓛(w,y) dμ(y). -/
def pot (k : ℂ → Y → ℝ) (μ : Measure Y) (w : ℂ) : ℝ := ∫ y, k w y ∂μ

/-- The kernel k(w,y) and its truncation kT r (w,y) at the radii 0 < r < r₁.  The points y are mapped to the sphere by ζ. -/
structure LogKer (ζ : Y → OnePoint ℂ) (k : ℂ → Y → ℝ) (kT : ℝ → ℂ → Y → ℝ) (FT : ℝ → ℂ → OnePoint ℂ → ℝ) (r₁ : ℝ) : Prop where
  mzeta : Measurable ζ
  pos : 0 < r₁
  meas : Measurable fun q : ℂ × Y => k q.1 q.2
  bdd : ∀ R : ℝ, ∃ B : ℝ, ∀ w, ‖w‖ ≤ R → ∀ y, k w y ≤ B
  int : ∀ r, 0 < r → r < r₁ → ∀ w y, CircleIntegrable (fun z => k z y) w r
  mean : ∀ r, 0 < r → r < r₁ → ∀ w y, circleAverage (fun z => k z y) w r = kT r w y
  onSphere : ∀ r w y, kT r w y = FT r w (ζ y)
  cont : ∀ r, 0 < r → r < r₁ → Continuous fun q : ℂ × OnePoint ℂ => FT r q.1 q.2
  lip : ∀ r r', 0 < r' → r' ≤ r → r < r₁ → ∀ w y, kT r' w y ≤ kT r w y ∧ kT r w y ≤ kT r' w y + Real.log (r / r')

namespace LogKer
variable {ζ : Y → OnePoint ℂ} {k : ℂ → Y → ℝ} {kT : ℝ → ℂ → Y → ℝ} {FT : ℝ → ℂ → OnePoint ℂ → ℝ} {r₁ : ℝ}
  {Λ : Type*} {l : Filter Λ} (hk : LogKer ζ k kT FT r₁)
include hk

/-- The truncated kernel as a continuous function on the sphere. -/
def sec {r : ℝ} (h0 : 0 < r) (h1 : r < r₁) (w : ℂ) : C(OnePoint ℂ, ℝ) :=
  ⟨FT r w, (hk.cont r h0 h1).comp (by fun_prop : Continuous fun p : OnePoint ℂ => (w, p))⟩

theorem sec_cont {r : ℝ} (h0 : 0 < r) (h1 : r < r₁) : Continuous (hk.sec h0 h1) :=
  (ContinuousMap.curry ⟨fun q : ℂ × OnePoint ℂ => FT r q.1 q.2, hk.cont r h0 h1⟩).continuous

theorem bound {r : ℝ} (h0 : 0 < r) (h1 : r < r₁) (w : ℂ) (y : Y) : |kT r w y| ≤ ‖hk.sec h0 h1 w‖ := by
  rw [hk.onSphere]; exact (hk.sec h0 h1 w).norm_coe_le_norm (ζ y)

theorem kT_meas {r : ℝ} (h0 : 0 < r) (h1 : r < r₁) (w : ℂ) : Measurable (kT r w) := by
  have h2 : kT r w = fun y => hk.sec h0 h1 w (ζ y) := funext fun y => hk.onSphere r w y
  rw [h2]
  exact (hk.sec h0 h1 w).continuous.measurable.comp hk.mzeta

theorem kT_int {r : ℝ} (h0 : 0 < r) (h1 : r < r₁) (w : ℂ) (μ : Measure Y) [IsFiniteMeasure μ] : Integrable (kT r w) μ :=
  Integrable.of_bound (hk.kT_meas h0 h1 w).aestronglyMeasurable _ (ae_of_all _ fun y => hk.bound h0 h1 w y)

theorem potT_eq {r : ℝ} (h0 : 0 < r) (h1 : r < r₁) (w : ℂ) (μ : Measure Y) : pot (kT r) μ w = ∫ y, hk.sec h0 h1 w (ζ y) ∂μ :=
  integral_congr_ae (ae_of_all _ fun y => hk.onSphere r w y)

/-- **The truncated potential is the circular mean of the potential.** -/
theorem mean_pot (μ : Measure Y) [IsFiniteMeasure μ] {r : ℝ} (h0 : 0 < r) (h1 : r < r₁) (w : ℂ) :
    CircleIntegrable (pot k μ) w r ∧ circleAverage (pot k μ) w r = pot (kT r) μ w := by
  obtain ⟨B, hB⟩ := hk.bdd (‖w‖ + r)
  have hπ := Real.two_pi_pos
  have hb : ∀ θ y, k (circleMap w r θ) y ≤ max B 0 := fun θ y => (hB _ (by
      have h2 := norm_add_le w (circleMap w r θ - w)
      rwa [add_sub_cancel, circleMap_sub_center, norm_circleMap_zero, abs_of_pos h0] at h2) y).trans (le_max_left _ _)
  have hm : Measurable fun q : ℝ × Y => k (circleMap w r q.1) q.2 :=
    hk.meas.comp (((continuous_circleMap w r).measurable.comp measurable_fst).prodMk measurable_snd)
  have hi : ∀ y, IntegrableOn (fun θ => k (circleMap w r θ) y) (Ioc 0 (2 * π)) := fun y =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hπ.le).1 (hk.int r h0 h1 w y)
  have hv : ∀ y, ∫ θ in Ioc 0 (2 * π), k (circleMap w r θ) y = 2 * π * kT r w y := fun y => by
    rw [← hk.mean r h0 h1 w y, circleAverage, smul_eq_mul, intervalIntegral.integral_of_le hπ.le, mul_inv_cancel_left₀ hπ.ne']
  have hint : Integrable (Function.uncurry fun θ y => k (circleMap w r θ) y) ((volume.restrict (Ioc 0 (2 * π))).prod μ) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨ae_of_all _ hi, ?_⟩
    refine Integrable.of_bound (hm.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
      (2 * π * (2 * max B 0 + ‖hk.sec h0 h1 w‖)) (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have h2 : ∫ θ in Ioc 0 (2 * π), ‖k (circleMap w r θ) y‖ ≤ ∫ θ in Ioc 0 (2 * π), (2 * max B 0 - k (circleMap w r θ) y) := by
      refine integral_mono (hi y).norm ((integrable_const _).sub (hi y)) fun θ => ?_
      have h3 := hb θ y
      have h4 := le_max_right B 0
      change |k (circleMap w r θ) y| ≤ 2 * max B 0 - k (circleMap w r θ) y
      exact abs_le.2 ⟨by linarith, by linarith⟩
    refine h2.trans ?_
    rw [integral_sub (integrable_const _) (hi y), hv, setIntegral_const, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), sub_zero, smul_eq_mul]
    have h5 := (abs_le.1 (hk.bound h0 h1 w y)).1
    nlinarith
  constructor
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hπ.le).2 hint.integral_prod_left
  · have h2 := intervalIntegral_integral_swap (μ := μ) (a := 0) (b := 2 * π) (f := fun θ y => k (circleMap w r θ) y)
      (by rwa [uIoc_of_le hπ.le])
    have h3 : ∫ θ in (0:ℝ)..2 * π, pot k μ (circleMap w r θ) = ∫ y, 2 * π * kT r w y ∂μ := by
      unfold pot
      rw [h2]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      change ∫ θ in (0:ℝ)..2 * π, k (circleMap w r θ) y = _
      rw [intervalIntegral.integral_of_le hπ.le]; exact hv y
    rw [circleAverage, h3, integral_const_mul, smul_eq_mul, inv_mul_cancel_left₀ hπ.ne']
    rfl

/-- **Convergence of the truncated potentials at a fixed radius**: weak convergence of the measures on the sphere implies uniform
convergence on compact sets. -/
theorem unif {μ : Λ → Measure Y} [∀ L, IsFiniteMeasure (μ L)] {μ₀ : Measure Y} [IsFiniteMeasure μ₀]
    (hμ : ∀ f : C(OnePoint ℂ, ℝ), Tendsto (fun L => ∫ y, f (ζ y) ∂(μ L)) l (𝓝 (∫ y, f (ζ y) ∂μ₀)))
    {r : ℝ} (h0 : 0 < r) (h1 : r < r₁) {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun L w => pot (kT r) (μ L) w) (pot (kT r) μ₀) l K := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK, Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε w₀ _
  have hmass : Tendsto (fun L => (μ L).real univ) l (𝓝 (μ₀.real univ)) := by
    have := hμ 1
    simpa using this
  set M := μ₀.real univ + 1 with hM
  have hM0 : 0 < M := by positivity
  have hη : 0 < ε / (3 * M) := by positivity
  have h2 := Metric.continuous_iff'.1 (hk.sec_cont h0 h1) w₀ _ hη
  refine ⟨_, mem_nhdsWithin_of_mem_nhds h2, ?_⟩
  filter_upwards [Metric.tendsto_nhds.1 (hμ (hk.sec h0 h1 w₀)) (ε/3) (by positivity),
    hmass.eventually (gt_mem_nhds (show μ₀.real univ < M by linarith))] with L h3 h4 w hw
  have hw' : ‖hk.sec h0 h1 w - hk.sec h0 h1 w₀‖ < ε / (3 * M) := by
    rw [← dist_eq_norm]; exact hw
  have key : ∀ (ν : Measure Y) [IsFiniteMeasure ν], ν.real univ < M →
      |pot (kT r) ν w - pot (kT r) ν w₀| < ε / 3 := fun ν _ hν => by
    unfold pot
    rw [← integral_sub (hk.kT_int h0 h1 w ν) (hk.kT_int h0 h1 w₀ ν)]
    have h5 := norm_integral_le_of_norm_le_const (μ := ν) (f := fun y => kT r w y - kT r w₀ y)
      (C := ‖hk.sec h0 h1 w - hk.sec h0 h1 w₀‖) (ae_of_all _ fun y => by
        rw [hk.onSphere, hk.onSphere]; exact (hk.sec h0 h1 w - hk.sec h0 h1 w₀).norm_coe_le_norm (ζ y))
    refine h5.trans_lt ?_
    have h6 : 0 ≤ ν.real univ := measureReal_nonneg
    calc ‖hk.sec h0 h1 w - hk.sec h0 h1 w₀‖ * ν.real univ ≤ ‖hk.sec h0 h1 w - hk.sec h0 h1 w₀‖ * M := by gcongr
      _ < ε / (3 * M) * M := by gcongr
      _ = ε / 3 := by field_simp
  have a1 := key (μ L) h4
  have a2 := key μ₀ (by linarith)
  have a3 : |pot (kT r) (μ L) w₀ - pot (kT r) μ₀ w₀| < ε / 3 := by
    rw [hk.potT_eq h0 h1, hk.potT_eq h0 h1, ← Real.dist_eq]; exact h3
  rw [Real.dist_eq]
  rw [abs_lt] at a1 a2 a3 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-- The truncated potential changes at most by μ(1) log(r/r') between the radii r' ≤ r. -/
theorem pot_lip (μ : Measure Y) [IsFiniteMeasure μ] {r r' : ℝ} (h0 : 0 < r') (h : r' ≤ r) (h1 : r < r₁) (w : ℂ) :
    |pot (kT r) μ w - pot (kT r') μ w| ≤ μ.real univ * Real.log (r / r') := by
  unfold pot
  rw [← integral_sub (hk.kT_int (h0.trans_le h) h1 w μ) (hk.kT_int h0 (h.trans_lt h1) w μ)]
  have h5 := norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => kT r w y - kT r' w y)
    (C := Real.log (r / r')) (ae_of_all _ fun y => by
      have h2 := hk.lip r r' h0 h h1 w y
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [h2.1])]
      linarith [h2.2])
  rwa [mul_comm] at h5

/-! ### The truncated difference of finitely many translates -/

section Translates
variable {μ₀ : Measure Y} [IsFiniteMeasure μ₀] {J : Type*} [Fintype J] {a : J → ℂ} {s : J → ℝ} {S₀ : ℂ → ℝ} {K U : Set ℂ} {γ : ℝ}

/-- **The truncation error tends uniformly to zero** (13b_precision.tex:223-227), in the form of a lower bound: if the difference
D(w) = S₀(w) + Σ_j s_j V(w+a_j) is at least γ almost everywhere on a neighbourhood U of the compact set K, then for all small
radii r the truncated difference is at least γ - ε at every point of K. -/
theorem trunc_ge (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hS₀ : ContinuousOn S₀ U)
    (hD : ∀ᵐ w, w ∈ U → γ ≤ S₀ w + ∑ j, s j * pot k μ₀ (w + a j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₂ > 0, r₂ < r₁ ∧ ∀ r, 0 < r → r ≤ r₂ → ∀ w ∈ K, closedBall w r ⊆ U ∧
      γ - ε ≤ S₀ w + ∑ j, s j * pot (kT r) μ₀ (w + a j) := by
  obtain ⟨r₃, h3, hr₃⟩ := mean_near hK hU hKU hS₀ (half_pos hε)
  refine ⟨min r₃ (r₁/2), lt_min h3 (half_pos hk.pos), (min_le_right _ _).trans_lt (half_lt_self hk.pos), fun r h0 hr w hw => ?_⟩
  have hrr : r < r₁ := (hr.trans (min_le_right _ _)).trans_lt (half_lt_self hk.pos)
  have hr3 := hr.trans (min_le_left _ _)
  refine ⟨(hr₃ r h0.le hr3 w hw).1, ?_⟩
  -- a radius r' close to r at which the lower bound holds almost everywhere on the circle
  set A := (∑ j, |s j|) * μ₀.real univ with hA
  have hA0 : 0 ≤ A := mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) measureReal_nonneg
  set η := ε / (2 * (A + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hlt : r * Real.exp (-η) < r := mul_lt_of_lt_one_right h0 (Real.exp_lt_one_iff.2 (by linarith))
  have hpos : 0 < r * Real.exp (-η) := by positivity
  have hne : (volume.restrict (Ioo (r * Real.exp (-η)) r)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]; linarith
  haveI := ae_neBot.2 hne
  have h4 : ∀ᵐ r' ∂(volume.restrict (Ioo (r * Real.exp (-η)) r)), ∀ᵐ θ ∂(volume.restrict (Ioo (-π) π)),
      (circleMap w r' θ ∈ U → γ ≤ S₀ (circleMap w r' θ) + ∑ j, s j * pot k μ₀ (circleMap w r' θ + a j)) :=
    ae_restrict_of_ae_restrict_of_subset (fun x hx => hpos.trans hx.1) (ae_circle hD w)
  obtain ⟨r', h5, h6⟩ := (h4.and (ae_restrict_mem measurableSet_Ioo)).exists
  have h0' := hpos.trans h6.1
  have hr' := h6.2.le
  obtain ⟨b1, b2, b3⟩ := hr₃ r' h0'.le (hr'.trans hr3) w hw
  -- the mean over the circle of radius r'
  have c1 : ∀ j, CircleIntegrable (fun z => s j * pot k μ₀ (z + a j)) w r' := fun j =>
    (circ_int_shift (hk.mean_pot μ₀ h0' (hr'.trans_lt hrr) (w + a j)).1).const_fun_smul (a := s j)
  have c2 : ∀ j, circleAverage (fun z => s j * pot k μ₀ (z + a j)) w r' = s j * pot (kT r') μ₀ (w + a j) := fun j => by
    have e1 := Real.circleAverage_fun_smul (a := s j) (f := fun z => pot k μ₀ (z + a j)) (c := w) (R := r')
    simp only [smul_eq_mul] at e1
    rw [e1, mean_shift, (hk.mean_pot μ₀ h0' (hr'.trans_lt hrr) (w + a j)).2]
  have c3 : CircleIntegrable (fun z => ∑ j, s j * pot k μ₀ (z + a j)) w r' := CircleIntegrable.fun_sum _ fun j _ => c1 j
  have h7 : γ ≤ circleAverage (fun z => S₀ z + ∑ j, s j * pot k μ₀ (z + a j)) w r' := by
    refine mean_ge (b2.fun_add c3) ?_
    filter_upwards [h5] with θ hθ
    refine hθ (b1 (sphere_subset_closedBall ?_))
    have := circleMap_mem_sphere w h0'.le θ
    exact this
  rw [circleAverage_fun_add b2 c3, circleAverage_fun_sum fun j _ => c1 j] at h7
  simp only [c2] at h7
  -- the change between r' and r
  have h8 : Real.log (r / r') ≤ η := by
    rw [Real.log_le_iff_le_exp (div_pos h0 h0'), div_le_iff₀ h0']
    calc r = Real.exp η * (r * Real.exp (-η)) := by
          rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ Real.exp η * r' := by gcongr; exact h6.1.le
  have h9 : ∑ j, s j * pot (kT r') μ₀ (w + a j) ≤ ∑ j, s j * pot (kT r) μ₀ (w + a j) + A * η := by
    have e1 : ∀ j, s j * pot (kT r') μ₀ (w + a j) ≤ s j * pot (kT r) μ₀ (w + a j) + |s j| * (μ₀.real univ * η) := fun j => by
      have e2 := hk.pot_lip μ₀ h0' hr' hrr (w + a j)
      have e3 : |pot (kT r) μ₀ (w + a j) - pot (kT r') μ₀ (w + a j)| ≤ μ₀.real univ * η :=
        e2.trans (mul_le_mul_of_nonneg_left h8 measureReal_nonneg)
      have e4 : |s j * (pot (kT r) μ₀ (w + a j) - pot (kT r') μ₀ (w + a j))| ≤ |s j| * (μ₀.real univ * η) := by
        rw [abs_mul]; gcongr
      linarith [(abs_le.1 e4).1]
    refine (Finset.sum_le_sum fun j _ => e1 j).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hA]; ring
  have h10 : A * η ≤ ε / 2 := by
    rw [hη, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith [(abs_le.1 b3).2]

/-- The mean of N⁻¹ log|Q| over a circle is the truncated potential up to the constant κ. -/
theorem mean_lg {μ : Measure Y} [IsFiniteMeasure μ] {Q : ℂ → ℂ} {κ N : ℝ} (hQ : Differentiable ℂ Q) {z₀ : ℂ} (hz₀ : Q z₀ ≠ 0)
    (hlg : ∀ z, Q z ≠ 0 → lg N (Q z) = pot k μ z + κ) {r : ℝ} (h0 : 0 < r) (h1 : r < r₁) (w : ℂ) :
    circleAverage (fun z => lg N (Q z)) w r = pot (kT r) μ w + κ := by
  have h2 : circleAverage (fun z => lg N (Q z)) w r = circleAverage (fun z => pot k μ z + κ) w r := by
    refine circleAverage_congr_codiscreteWithin ?_ h0.ne'
    have h3 : Q ⁻¹' {0}ᶜ ∈ codiscrete ℂ :=
      (AnalyticOnNhd.preimage_zero_mem_codiscrete (fun z _ => hQ.analyticAt z) hz₀)
    filter_upwards [codiscreteWithin_mono (subset_univ (sphere w |r|)) h3] with z hz
    exact hlg z hz
  obtain ⟨h3, h4⟩ := hk.mean_pot μ h0 h1 w
  rw [h2, circleAverage_fun_add h3 (circleIntegrable_const κ w r), h4, circleAverage_const]

/-- **The comparison** (13b_precision.tex:242-250) up to the cost of the truncation.  Let the measures μ_L of the zeros converge
weakly and let N_L⁻¹ log|Q_L| be the potential of μ_L up to a constant.  Let S_L → S₀ uniformly on the compact set K and let
S₀(w) + Σ_j s_j V(w+a_j) ≥ γ almost everywhere on a neighbourhood U of K, Σ_j s_j = 0.  Let the points p_{L,i} contain the zeros
in U of all translates Q_L(·+a_j) with multiplicity.  Then for every γ' < γ and every small radius r, for all large L and at all
w ∈ K that are none of these points, S_L(w) + Σ_j s_j N_L⁻¹ log|Q_L(w+a_j)| is at least γ' minus Σ_j max(s_j,0) times the cost
divided by N_L. -/
theorem compare {N : Λ → ℝ} (hN : ∀ L, 0 ≤ N L) {μ : Λ → Measure Y} [∀ L, IsFiniteMeasure (μ L)]
    (hμ : ∀ f : C(OnePoint ℂ, ℝ), Tendsto (fun L => ∫ y, f (ζ y) ∂(μ L)) l (𝓝 (∫ y, f (ζ y) ∂μ₀)))
    {Q : Λ → ℂ → ℂ} {κ : Λ → ℝ} (hQ : ∀ L, Differentiable ℂ (Q L))
    (hlg : ∀ L z, Q L z ≠ 0 → lg (N L) (Q L z) = pot k (μ L) z + κ L) (hs : ∑ j, s j = 0)
    {S : Λ → ℂ → ℝ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hS₀ : ContinuousOn S₀ U)
    (hS : TendstoUniformlyOn S S₀ l K) (hD : ∀ᵐ w, w ∈ U → γ ≤ S₀ w + ∑ j, s j * pot k μ₀ (w + a j))
    {ι : Λ → Type*} [∀ L, Fintype (ι L)] {p : ∀ L, ι L → ℂ}
    (hp : ∀ᶠ L in l, ∀ j, ∀ u ∈ U, analyticOrderAt (fun z => Q L (z + a j)) u ≤ mul (p L) u) {γ' : ℝ} (hγ : γ' < γ) :
    ∃ r₂ > 0, ∀ r, 0 < r → r ≤ r₂ → ∀ᶠ L in l, ∀ w ∈ K, (∀ i, p L i ≠ w) → (∀ j, Q L (w + a j) ≠ 0) ∧
      γ' - (∑ j, max (s j) 0) * (cost (p L) r w / N L) ≤ S L w + ∑ j, s j * lg (N L) (Q L (w + a j)) := by
  set ε := (γ - γ') / 3 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨r₂, h2, h2', hr₂⟩ := hk.trunc_ge hK hU hKU hS₀ hD hε0
  refine ⟨r₂, h2, fun r h0 hr => ?_⟩
  have h1 : r < r₁ := hr.trans_lt h2'
  set A := ∑ j, |s j| with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hT : ∀ᶠ L in l, ∀ j, ∀ w ∈ K, |pot (kT r) (μ L) (w + a j) - pot (kT r) μ₀ (w + a j)| < ε / (A + 1) := by
    refine eventually_all.2 fun j => ?_
    have h3 := hk.unif hμ h0 h1 (hK.image (by fun_prop : Continuous fun w => w + a j))
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 h3 _ (by positivity : 0 < ε / (A + 1))] with L hL w hw
    rw [← Real.dist_eq, dist_comm]
    exact hL _ (mem_image_of_mem _ hw)
  filter_upwards [hT, hp, Metric.tendstoUniformlyOn_iff.1 hS ε hε0] with L hTL hpL hSL w hw hwp
  obtain ⟨hball, hge⟩ := hr₂ r h0 hr w hw
  have hwU := hKU hw
  have han : ∀ j, AnalyticOnNhd ℂ (fun z => Q L (z + a j)) (closedBall w r) := fun j z _ =>
    ((hQ L).comp (by fun_prop : Differentiable ℂ fun z => z + a j)).analyticAt z
  have hne : ∀ j, Q L (w + a j) ≠ 0 := fun j =>
    ne_zero_of_mul (f := fun z => Q L (z + a j)) (han j w (mem_closedBall_self h0.le)) (hpL j w hwU) hwp
  refine ⟨hne, ?_⟩
  -- Jensen's formula for each translate
  have hc0 : 0 ≤ cost (p L) r w / N L := div_nonneg (cost_nonneg (fun i => dist_pos.2 (hwp i).symm) r) (hN L)
  have hJ : ∀ j, pot (kT r) (μ L) (w + a j) + κ L - cost (p L) r w / N L ≤ lg (N L) (Q L (w + a j)) ∧
      lg (N L) (Q L (w + a j)) ≤ pot (kT r) (μ L) (w + a j) + κ L := fun j => by
    obtain ⟨e1, e2⟩ := jensen_cost h0 (han j) hwp fun u hu => hpL j u (hball hu)
    have e3 : circleAverage (fun z => Real.log ‖Q L (z + a j)‖) w r / N L = pot (kT r) (μ L) (w + a j) + κ L := by
      rw [← hk.mean_lg (hQ L) (hne j) (hlg L) h0 h1 (w + a j), ← mean_shift]
      have e4 := Real.circleAverage_fun_smul (a := (N L)⁻¹) (f := fun z => Real.log ‖Q L (z + a j)‖) (c := w) (R := r)
      simp only [smul_eq_mul] at e4
      unfold lg
      simp only [div_eq_inv_mul]
      exact e4.symm
    rw [← e3]
    unfold lg
    constructor
    · rw [← sub_div]; exact div_le_div_of_nonneg_right e1 (hN L)
    · exact div_le_div_of_nonneg_right e2 (hN L)
  have h3 : ∑ j, (s j * pot (kT r) μ₀ (w + a j) + s j * κ L - |s j| * (ε / (A + 1)) - max (s j) 0 * (cost (p L) r w / N L)) ≤
      ∑ j, s j * lg (N L) (Q L (w + a j)) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have e1 := hJ j
    have e2 : s j * pot (kT r) μ₀ (w + a j) - |s j| * (ε / (A + 1)) ≤ s j * pot (kT r) (μ L) (w + a j) := by
      have e3 : |s j * (pot (kT r) (μ L) (w + a j) - pot (kT r) μ₀ (w + a j))| ≤ |s j| * (ε / (A + 1)) := by
        rw [abs_mul]; gcongr; exact (hTL j w hw).le
      linarith [(abs_le.1 e3).1]
    rcases le_total 0 (s j) with h | h
    · rw [max_eq_left h]
      nlinarith [mul_le_mul_of_nonneg_left e1.1 h]
    · rw [max_eq_right h]
      nlinarith [mul_le_mul_of_nonpos_left e1.2 h]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.sum_mul, hs, zero_mul, add_zero] at h3
  have h4 : A * (ε / (A + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  have h5 := hSL w hw
  rw [Real.dist_eq] at h5
  have h6 : γ - 3 * ε = γ' := by rw [hε]; ring
  linarith [(abs_lt.1 h5).2]

end Translates
end LogKer
end Kernel

#print axioms ae_circle
#print axioms LogKer.mean_pot
#print axioms LogKer.unif
#print axioms LogKer.trunc_ge
#print axioms LogKer.compare

end XXZ.AnnalsGibbs.TBA.Trunc
end
