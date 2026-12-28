import AnnalsGibbs.ClaudeTBAResp
import AnnalsGibbs.ClaudeTBAGap
import AnnalsGibbs.ClaudeTBASrcP
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
The solution of the exact relations of the elimination at a rational angle as an analytic function of their source
(08_easyplane.tex:307-325).

On the bounded continuous complex functions of a row 1, …, J_* and a rapidity let 𝒦 be the operator (4.22) and Φ the map
δl ↦ δh.  Φ is analytic near 0, and 1 - 𝒦Φ'(0) = 1 - 𝒦q⁰ is bijective by Lemma 4.5.  Hence x = 𝒦Φ(x) + y has exactly one solution
near 0 for small y, and x, as well as the value a + (s_α * Φ(x)_1)(0) - r, is an analytic function of (y, r).  For the source
y = 4π b sin(πα) e₁ s_α the solution is l(b) - l⁰ of (4.22), with the value P(b) + b e_*.  The derivative of the solution in
the direction iπ a^{(k)}(x₀ - ·) is the response to a pair of dimension D_k, with the value iπ (f_{D_k} + s_α * r'_1)(x₀).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Taylor

/-! ### The solution as an analytic function of the source -/

section Solution
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Let Ψ be analytic near 0 with Ψ(0) = 0 and let 1 - Ψ'(0) be bijective.  Then near 0 the equation x = Ψ(x) + y has exactly one
solution x = G(y), and G is analytic. -/
theorem exists_solution [CompleteSpace E] {Ψ : E → E} (h : ContDiffAt ℂ ω Ψ 0) (h0 : Ψ 0 = 0)
    (hb : Function.Bijective fun v => v - fderiv ℂ Ψ 0 v) :
    ∃ G : E → E, ContDiffAt ℂ ω G 0 ∧ G 0 = 0 ∧ (∀ᶠ y in 𝓝 0, G y = Ψ (G y) + y) ∧ ∀ᶠ x in 𝓝 0, G (x - Ψ x) = x := by
  let L : E →L[ℂ] E := ContinuousLinearMap.id ℂ E - fderiv ℂ Ψ 0
  let e : E ≃L[ℂ] E := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.2 hb.1) (LinearMap.range_eq_top.2 hb.2)
  have hT : ContDiffAt ℂ ω (fun x => x - Ψ x) 0 := contDiffAt_id.sub h
  have hT' : HasFDerivAt (fun x => x - Ψ x) (e : E →L[ℂ] E) 0 :=
    (hasFDerivAt_id (0:E)).sub (h.differentiableAt (by simp)).hasFDerivAt
  have hs := hT.hasStrictFDerivAt hT' (by simp)
  have e0 : (0:E) - Ψ 0 = 0 := by rw [h0, sub_zero]
  have h1 := hT.to_localInverse hT' (by simp)
  have h2 := hT.localInverse_apply_image hT' (by simp)
  have h3 := hs.eventually_right_inverse
  have h4 := hs.eventually_left_inverse
  simp only [e0] at h1 h2 h3
  exact ⟨_, h1, h2, h3.mono fun y hy => eq_add_of_sub_eq' hy, h4⟩

/-- An operator 𝒦 and a nonlinearity Φ, analytic near 0 with Φ(0) = 0, for which 1 - 𝒦Φ'(0) is bijective. -/
structure Closed (K : E →L[ℂ] E) (Φ : E → E) : Prop where
  smooth : ContDiffAt ℂ ω Φ 0
  zero : Φ 0 = 0
  bij : Function.Bijective fun v => v - K (fderiv ℂ Φ 0 v)

namespace Closed
variable {K : E →L[ℂ] E} {Φ : E → E} (C : Closed K Φ) (ℓ : E →L[ℂ] F)
include C

theorem fderiv_comp {x : E} (h : DifferentiableAt ℂ Φ x) (v : E) : fderiv ℂ (fun x => K (Φ x)) x v = K (fderiv ℂ Φ x v) := by
  have h1 : HasFDerivAt (fun x => K (Φ x)) (K.comp (fderiv ℂ Φ x)) x := K.hasFDerivAt.comp x h.hasFDerivAt
  rw [h1.fderiv]; rfl

theorem source_tendsto : Tendsto (fun x => x - K (Φ x)) (𝓝 0) (𝓝 0) := by
  have h : ContinuousAt (fun x => x - K (Φ x)) 0 :=
    continuousAt_id.sub (K.continuous.continuousAt.comp C.smooth.continuousAt)
  simpa [ContinuousAt, C.zero] using h

variable [CompleteSpace E]

theorem exists_map : ∃ G : E → E, ContDiffAt ℂ ω G 0 ∧ G 0 = 0 ∧ (∀ᶠ y in 𝓝 0, G y = K (Φ (G y)) + y) ∧
    ∀ᶠ x in 𝓝 0, G (x - K (Φ x)) = x := by
  refine exists_solution (Ψ := fun x => K (Φ x)) (K.contDiff.contDiffAt.comp 0 C.smooth) (by rw [C.zero, map_zero]) ?_
  have h := C.fderiv_comp (C.smooth.differentiableAt (by simp))
  simp only [h]
  exact C.bij

/-- For x near 0 the operator 1 - 𝒦Φ'(x) is injective. -/
theorem injective_near : ∀ᶠ x in 𝓝 0, ∀ v, v = K (fderiv ℂ Φ x v) → v = 0 := by
  let L : E → E →L[ℂ] E := fun x => ContinuousLinearMap.id ℂ E - K.comp (fderiv ℂ Φ x)
  let e : E ≃L[ℂ] E := ContinuousLinearEquiv.ofBijective (L 0) (LinearMap.ker_eq_bot.2 C.bij.1)
    (LinearMap.range_eq_top.2 C.bij.2)
  have h1 : ContinuousAt L 0 := by
    have h2 : ContinuousAt (fderiv ℂ Φ) 0 := (C.smooth.fderiv_right (m := ω) (by simp)).continuousAt
    exact continuousAt_const.sub (((ContinuousLinearMap.compL ℂ E E E K).continuous.continuousAt).comp h2)
  have h3 : L 0 = (e : E →L[ℂ] E) := rfl
  have h4 := h1.eventually (h3 ▸ ContinuousLinearEquiv.nhds e)
  filter_upwards [h4] with x hx v hv
  obtain ⟨e', he'⟩ := hx
  have h5 : e' v = 0 := by
    have : (e' : E →L[ℂ] E) v = L x v := by rw [he']
    change (e' : E →L[ℂ] E) v = 0
    rw [this]
    change v - K (fderiv ℂ Φ x v) = 0
    exact sub_eq_zero.2 hv
  exact (map_eq_zero_iff e' e'.injective).1 h5

/-- **The value as an analytic function of the source.**  There is a function f(y, r), analytic near 0, with
f(y, r) = a + ℓ(Φ(x)) - r for the solution x = 𝒦Φ(x) + y near 0, and with the derivative ℓ(Φ'(x)u) - r' in the direction (v, r'),
where u = 𝒦(Φ'(x)u) + v. -/
theorem exists_value (a : F) : ∃ f : E × F → F, ContDiffAt ℂ ω f 0 ∧
    (∀ᶠ x in 𝓝 (0:E), ∀ r, f (x - K (Φ x), r) = a + ℓ (Φ x) - r) ∧
    ∀ᶠ x in 𝓝 (0:E), ∀ r u v r', u = K (fderiv ℂ Φ x u) + v →
      fderiv ℂ f (x - K (Φ x), r) (v, r') = ℓ (fderiv ℂ Φ x u) - r' := by
  obtain ⟨G, hG, hG0, hG1, hG2⟩ := C.exists_map
  have hf : ContDiffAt ℂ ω (fun p : E × F => a + ℓ (Φ (G p.1)) - p.2) 0 := by
    have h1 : ContDiffAt ℂ ω (fun p : E × F => Φ (G p.1)) 0 := by
      refine ContDiffAt.comp (0 : E × F) (f := fun p : E × F => G p.1) (g := Φ) ?_
        (ContDiffAt.comp (0 : E × F) (f := fun p : E × F => p.1) (g := G) hG contDiffAt_fst)
      change ContDiffAt ℂ ω Φ (G 0); rw [hG0]; exact C.smooth
    exact (contDiffAt_const.add (ℓ.contDiff.contDiffAt.comp (0 : E × F) h1)).sub contDiffAt_snd
  refine ⟨_, hf, hG2.mono fun x hx r => by simp only [hx], ?_⟩
  have hΦ : ∀ᶠ x in 𝓝 (0:E), DifferentiableAt ℂ Φ x :=
    (C.smooth.eventually (by simp)).mono fun x hx => hx.differentiableAt (by simp)
  have hGd : ∀ᶠ y in 𝓝 (0:E), DifferentiableAt ℂ G y := (hG.eventually (by simp)).mono fun x hx => hx.differentiableAt (by simp)
  filter_upwards [hG2, hΦ, C.injective_near, C.source_tendsto.eventually hGd, C.source_tendsto.eventually hG1.eventually_nhds]
    with x h2 h4 h5 h6 h7 r u v r' h3
  set y := x - K (Φ x) with hy
  have dG := h6.hasFDerivAt
  have dΦ : HasFDerivAt Φ (fderiv ℂ Φ x) (G y) := by rw [h2]; exact h4.hasFDerivAt
  have d1 : HasFDerivAt (fun y => Φ (G y)) ((fderiv ℂ Φ x).comp (fderiv ℂ G y)) y := dΦ.comp y dG
  have d2 : HasFDerivAt G (K.comp ((fderiv ℂ Φ x).comp (fderiv ℂ G y)) + ContinuousLinearMap.id ℂ E) y :=
    ((K.hasFDerivAt.comp y d1).add (hasFDerivAt_id _)).congr_of_eventuallyEq h7
  have e1 : fderiv ℂ G y v = K (fderiv ℂ Φ x (fderiv ℂ G y v)) + v := congrArg (fun A : E →L[ℂ] E => A v) (dG.unique d2)
  have e2 : fderiv ℂ G y v = u := by
    refine sub_eq_zero.1 (h5 _ ?_)
    rw [map_sub, map_sub]
    nth_rewrite 1 [e1, h3]
    abel
  have d3 : HasFDerivAt (fun p : E × F => a + ℓ (Φ (G p.1)) - p.2)
      ((ℓ.comp ((fderiv ℂ Φ x).comp (fderiv ℂ G y))).comp (ContinuousLinearMap.fst ℂ E F) -
        ContinuousLinearMap.snd ℂ E F) (y, r) := by
    refine HasFDerivAt.sub (HasFDerivAt.const_add a ?_) hasFDerivAt_snd
    exact (ℓ.hasFDerivAt.comp y d1).comp (y, r) (f := fun p : E × F => p.1) (g := fun y => ℓ (Φ (G y))) hasFDerivAt_fst
  rw [d3.fderiv]
  change ℓ (fderiv ℂ Φ x (fderiv ℂ G y v)) - r' = _
  rw [e2]

end Closed
end Solution

end XXZ.AnnalsGibbs.TBA.Taylor

namespace XXZ.AnnalsGibbs.TBA.Plane.Tay

/-! ### The operator 𝒦 on bounded continuous complex functions -/

section Conv
variable (ν : Measure ℝ) [IsFiniteMeasure ν]

theorem int_shift (f : ℝ →ᵇ ℂ) (x : ℝ) : Integrable (fun y => f (x - y)) ν :=
  (integrable_const ‖f‖).mono' (f.continuous.comp (by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun y => f.norm_coe_le_norm _)

/-- (ν * f)(x) = ∫ f(x-y) dν(y) on the bounded continuous complex functions. -/
def cvC : (ℝ →ᵇ ℂ) →L[ℂ] (ℝ →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ofNormedAddCommGroup (fun x => ∫ y, f (x - y) ∂ν)
        (continuous_of_dominated (bound := fun _ => ‖f‖) (fun x => (f.continuous.comp (by fun_prop)).aestronglyMeasurable)
          (fun x => Eventually.of_forall fun y => f.norm_coe_le_norm _) (integrable_const _)
          (Eventually.of_forall fun y => f.continuous.comp (by fun_prop))) (ν.real univ * ‖f‖) (fun x => by
            have h := norm_integral_le_of_norm_le_const (μ := ν) (f := fun y => f (x - y)) (C := ‖f‖)
              (Eventually.of_forall fun y => f.norm_coe_le_norm _)
            rwa [mul_comm] at h)
      map_add' := fun f g => by ext x; exact integral_add (int_shift ν f x) (int_shift ν g x)
      map_smul' := fun c f => by ext x; exact integral_const_mul c _ }
    (ν.real univ) fun f => (norm_le (by positivity)).2 fun x => by
      have h := norm_integral_le_of_norm_le_const (μ := ν) (f := fun y => f (x - y)) (C := ‖f‖)
        (Eventually.of_forall fun y => f.norm_coe_le_norm _)
      rwa [mul_comm] at h

theorem cvC_apply (f : ℝ →ᵇ ℂ) (x : ℝ) : cvC ν f x = ∫ y, f (x - y) ∂ν := rfl

end Conv

/-- The real part. -/
def reB : (ℝ →ᵇ ℂ) →L[ℝ] (ℝ →ᵇ ℝ) := Complex.reCLM.compLeftContinuousBounded ℝ
/-- The imaginary part. -/
def imB : (ℝ →ᵇ ℂ) →L[ℝ] (ℝ →ᵇ ℝ) := Complex.imCLM.compLeftContinuousBounded ℝ
/-- Real functions as complex functions. -/
def ofB : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℂ) := Complex.ofRealCLM.compLeftContinuousBounded ℝ

theorem reB_apply (f : ℝ →ᵇ ℂ) (x : ℝ) : reB f x = (f x).re := rfl
theorem imB_apply (f : ℝ →ᵇ ℂ) (x : ℝ) : imB f x = (f x).im := rfl
theorem ofB_apply (f : ℝ →ᵇ ℝ) (x : ℝ) : ofB f x = (f x : ℂ) := rfl

theorem reB_cvC (ν : Measure ℝ) [IsFiniteMeasure ν] (f : ℝ →ᵇ ℂ) : reB (cvC ν f) = cvB ν (reB f) := by
  ext x; exact (Complex.reCLM.integral_comp_comm (int_shift ν f x)).symm

theorem imB_cvC (ν : Measure ℝ) [IsFiniteMeasure ν] (f : ℝ →ᵇ ℂ) : imB (cvC ν f) = cvB ν (imB f) := by
  ext x; exact (Complex.imCLM.integral_comp_comm (int_shift ν f x)).symm

/-- The bounded continuous complex functions of a row 1, …, J and a rapidity. -/
abbrev TabC (J : ℕ) : Type := Fin J → (ℝ →ᵇ ℂ)

variable {α : ℝ} {J : ℕ}

/-- Row j, zero outside 1, …, J. -/
def rowC (j : ℕ) : TabC J →L[ℂ] (ℝ →ᵇ ℂ) :=
  if h : 1 ≤ j ∧ j ≤ J then ContinuousLinearMap.proj (⟨j-1, by omega⟩ : Fin J) else 0

theorem rowC_of (Y : TabC J) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) : rowC j Y = Y ⟨j-1, by omega⟩ := by
  unfold rowC; rw [dite_eq_left ⟨h1, h2⟩]; rfl

theorem rowC_succ (Y : TabC J) (i : Fin J) : rowC (i+1) Y = Y i := by
  rw [rowC_of Y (by omega) (by omega)]; rfl

/-- 𝒦 on the bounded continuous complex functions of a table with J rows. -/
def KC (α : ℝ) (J : ℕ) : TabC J →L[ℂ] TabC J := ContinuousLinearMap.pi fun i =>
  (if 2 ≤ (i:ℕ)+1 then (((row α (i+1)).σ * (row α (i+1-1)).σ : ℝ) : ℂ) • (cvC (sM (row α (i+1)).c)).comp (rowC (i+1-1)) else 0) +
  (if (((i:ℕ)+1 : ℕ) : ℕ∞) < J then (cvC (sM (row α (i+1+1)).c)).comp (rowC (i+1+1)) else 0) +
  (if (row α (i+1)).sw then (cvC (dM (row α (i+1)).c (row α (i+1)).d)).comp (rowC (i+1)) else 0)

theorem reB_smul (c : ℝ) (f : ℝ →ᵇ ℂ) : reB ((c:ℂ) • f) = c • reB f := by
  ext x; change ((c:ℂ) * f x).re = c * (f x).re; rw [Complex.re_ofReal_mul]

theorem imB_smul (c : ℝ) (f : ℝ →ᵇ ℂ) : imB ((c:ℂ) • f) = c • imB f := by
  ext x; change ((c:ℂ) * f x).im = c * (f x).im; rw [Complex.im_ofReal_mul]

theorem reB_KC (Y : TabC J) (i : Fin J) : reB (KC α J Y i) = KB α J (fun j => reB (rowC j Y)) (i+1) := by
  unfold KC KB
  rw [ContinuousLinearMap.pi_apply, add_apply, add_apply, map_add, map_add]
  congr 1
  · congr 1
    · split_ifs
      · rw [smul_apply, reB_smul, ContinuousLinearMap.comp_apply, reB_cvC]
      · exact map_zero _
    · split_ifs
      · rw [ContinuousLinearMap.comp_apply, reB_cvC]
      · exact map_zero _
  · split_ifs
    · rw [ContinuousLinearMap.comp_apply, reB_cvC]
    · exact map_zero _

theorem imB_KC (Y : TabC J) (i : Fin J) : imB (KC α J Y i) = KB α J (fun j => imB (rowC j Y)) (i+1) := by
  unfold KC KB
  rw [ContinuousLinearMap.pi_apply, add_apply, add_apply, map_add, map_add]
  congr 1
  · congr 1
    · split_ifs
      · rw [smul_apply, imB_smul, ContinuousLinearMap.comp_apply, imB_cvC]
      · exact map_zero _
    · split_ifs
      · rw [ContinuousLinearMap.comp_apply, imB_cvC]
      · exact map_zero _
  · split_ifs
    · rw [ContinuousLinearMap.comp_apply, imB_cvC]
    · exact map_zero _

/-- This is the operator (4.22) on complex functions. -/
theorem KC_apply (h : IsLen α J) (Y : TabC J) (i : Fin J) {f : ℕ → ℝ → ℂ} (hf : ∀ l : Fin J, ∀ y, Y l y = f (l+1) y) (x : ℝ) :
    KC α J Y i x = KPc α J f (i+1) x := by
  have hj : 1 ≤ (i:ℕ)+1 := by omega
  have hJ : (((i:ℕ)+1 : ℕ) : ℕ∞) ≤ J := by exact_mod_cast i.2
  have e : ∀ l : ℕ, 1 ≤ l → (l:ℕ∞) ≤ J → ∀ y, rowC l Y y = f l y := fun l h1 h2 y => by
    have h3 : l ≤ J := by exact_mod_cast h2
    rw [rowC_of Y h1 h3, hf]
    congr 1
    change l - 1 + 1 = l
    omega
  apply Complex.ext
  · change reB (KC α J Y i) x = KP α J (fun i y => (f i y).re) (i+1) x
    rw [reB_KC, ← KP_KB h hj hJ]
    refine KP_congr (fun l h1 h2 y => ?_) hj hJ x
    rw [reB_apply, e l h1 h2]
  · change imB (KC α J Y i) x = KP α J (fun i y => (f i y).im) (i+1) x
    rw [imB_KC, ← KP_KB h hj hJ]
    refine KP_congr (fun l h1 h2 y => ?_) hj hJ x
    rw [imB_apply, e l h1 h2]

/-! ### Analytic functions of bounded continuous functions -/

/-- Composition with a function g that is analytic at 0 is an analytic map of C_b into itself near 0. -/
theorem exists_super {Y : Type*} [TopologicalSpace Y] [Nonempty Y] {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    ∃ G : (Y →ᵇ ℂ) → (Y →ᵇ ℂ), ∃ r > 0, ContDiffAt ℂ ω G 0 ∧ ∀ f, ‖f‖ < r → ∀ y, G f y = g (f y) := by
  obtain ⟨p, r, hp⟩ := hg
  have hr := hp.r_pos
  let P : FormalMultilinearSeries ℂ (Y →ᵇ ℂ) (Y →ᵇ ℂ) := FormalMultilinearSeries.ofScalars (Y →ᵇ ℂ) p.coeff
  have hP : p.radius ≤ P.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun s hs => ?_
    obtain ⟨C, hC, h1⟩ := p.norm_mul_pow_le_of_lt_radius hs
    refine P.le_radius_of_bound C fun n => ?_
    have h2 : ‖P n‖ = ‖p n‖ := by
      rw [FormalMultilinearSeries.ofScalars_norm, FormalMultilinearSeries.norm_apply_eq_norm_coef]
    rw [h2]; exact h1 n
  have hP0 : 0 < P.radius := hr.trans_le (hp.r_le.trans hP)
  obtain ⟨s, hs0, hs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr
  have hs0' : 0 < (s:ℝ) := by exact_mod_cast hs0
  have hB := P.hasFPowerSeriesOnBall hP0
  refine ⟨P.sum, s, hs0', hB.analyticAt.contDiffAt, fun f hf y => ?_⟩
  have hf1 : f ∈ Metric.eball (0 : Y →ᵇ ℂ) P.radius := by
    rw [mem_eball_zero_iff]
    refine lt_of_lt_of_le ?_ (hs.le.trans (hp.r_le.trans hP))
    rw [eNorm_eq_nnNorm]
    exact_mod_cast (show ‖f‖₊ < s from hf)
  have h1 := hB.hasSum hf1
  rw [zero_add] at h1
  have h2 := h1.map (evalCLM ℂ y) (evalCLM ℂ y).continuous
  have hy : ‖f y‖ < s := (f.norm_coe_le_norm y).trans_lt hf
  have hy1 : f y ∈ Metric.eball (0:ℂ) r := by
    rw [mem_eball_zero_iff]
    refine lt_of_lt_of_le ?_ hs.le
    rw [eNorm_eq_nnNorm]
    exact_mod_cast (show ‖f y‖₊ < s from hy)
  have h3 := hp.hasSum hy1
  rw [zero_add] at h3
  refine h2.unique ?_
  convert h3 using 1
  funext n
  change (P n fun _ => f) y = _
  rw [FormalMultilinearSeries.ofScalars_apply_eq, FormalMultilinearSeries.apply_eq_pow_smul_coeff]
  change p.coeff n * (f ^ n) y = f y ^ n • p.coeff n
  rw [pow_apply, smul_eq_mul, mul_comm]

/-- The deviation of h_j as a function of the deviation of l_j, for complex arguments: log(1 + β(eᵗ-1) + γ(e²ᵗ-1)). -/
def gC (α z : ℝ) (j : ℕ) (t : ℂ) : ℂ :=
  Complex.log (1 - wt₁ α j z - wt₂ α j z + wt₁ α j z * Complex.exp t + wt₂ α j z * Complex.exp (2*t))

theorem gC_ofReal (α z : ℝ) (j : ℕ) (t : ℝ) : gC α z j t = (phi (wt₁ α j z) (wt₂ α j z) t : ℝ) := by
  unfold gC phi den
  rw [Complex.ofReal_log]
  · push_cast; rfl
  · exact (den_pos (wt_wt α j z) t).le

theorem gC_analytic (α z : ℝ) (j : ℕ) : AnalyticAt ℂ (gC α z j) 0 := by
  unfold gC
  refine AnalyticAt.clog (by fun_prop) ?_
  simp only [mul_zero, Complex.exp_zero, mul_one]
  rw [show (1:ℂ) - wt₁ α j z - wt₂ α j z + wt₁ α j z + wt₂ α j z = 1 by ring]
  exact Complex.one_mem_slitPlane

theorem gC_deriv (α z : ℝ) (j : ℕ) (t : ℝ) : HasDerivAt (gC α z j) (fl (wt₁ α j z) (wt₂ α j z) t : ℝ) t := by
  have hp := den_pos (wt_wt α j z) t
  have e : (1:ℂ) - wt₁ α j z - wt₂ α j z + wt₁ α j z * Complex.exp t + wt₂ α j z * Complex.exp (2*t) =
      (den (wt₁ α j z) (wt₂ α j z) t : ℝ) := by unfold den; push_cast; ring
  have h1 : HasDerivAt (fun t : ℂ => (1:ℂ) - wt₁ α j z - wt₂ α j z + wt₁ α j z * Complex.exp t + wt₂ α j z * Complex.exp (2*t))
      (wt₁ α j z * Complex.exp t + wt₂ α j z * (Complex.exp (2*t) * 2)) (t:ℂ) := by
    have h2 : HasDerivAt (fun t : ℂ => 2*t) 2 (t:ℂ) := by simpa using (hasDerivAt_id (t:ℂ)).const_mul 2
    exact (((Complex.hasDerivAt_exp _).const_mul _).const_add _).add (h2.cexp.const_mul _)
  have h3 := h1.clog (by rw [e]; exact Or.inl (by simpa using hp))
  rw [e] at h3
  refine h3.congr_deriv ?_
  unfold fl
  push_cast; ring

/-- The nonlinearity of the table is an analytic map near 0 in the uniform norm. -/
theorem exists_phi (α z : ℝ) (J : ℕ) : ∃ Φ : TabC J → TabC J, ∃ r > 0, ContDiffAt ℂ ω Φ 0 ∧
    ∀ Y, ‖Y‖ < r → ∀ i x, Φ Y i x = gC α z (i+1) (Y i x) := by
  choose G r hr h1 h2 using fun i : Fin J => exists_super (Y := ℝ) (gC_analytic α z (i+1))
  obtain ⟨s, hs0, hs⟩ : ∃ s > 0, ∀ i, s ≤ r i := by
    rcases isEmpty_or_nonempty (Fin J) with h | h
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min r
      exact ⟨r i, hr i, hi⟩
  refine ⟨fun Y i => G i (Y i), s, hs0, contDiffAt_pi.2 fun i => ?_, fun Y hY i x => ?_⟩
  · exact ContDiffAt.comp (0 : TabC J) (f := fun Y : TabC J => Y i) (g := G i) (h1 i)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin J => (ℝ →ᵇ ℂ)) i).contDiff.contDiffAt
  · exact h2 i (Y i) (((norm_le_pi_norm Y i).trans_lt hY).trans_le (hs i)) x

/-- δh as a function of δl. -/
def PhiC (α z : ℝ) (J : ℕ) : TabC J → TabC J := (exists_phi α z J).choose

theorem PhiC_spec (α z : ℝ) (J : ℕ) : ∃ r > 0, ContDiffAt ℂ ω (PhiC α z J) 0 ∧
    ∀ Y, ‖Y‖ < r → ∀ i x, PhiC α z J Y i x = gC α z (i+1) (Y i x) := (exists_phi α z J).choose_spec

/-- Near 0 the derivative of the nonlinearity at a real function is the multiplication by the filling. -/
theorem PhiC_deriv (α z : ℝ) (J : ℕ) : ∀ᶠ Y in 𝓝 (0 : TabC J), ∀ (i : Fin J) (x t : ℝ), Y i x = (t:ℂ) → ∀ V : TabC J,
    fderiv ℂ (PhiC α z J) Y V i x = (fl (wt₁ α (i+1) z) (wt₂ α (i+1) z) t : ℝ) * V i x := by
  obtain ⟨r, hr, h1, h2⟩ := PhiC_spec α z J
  filter_upwards [Metric.ball_mem_nhds (0 : TabC J) hr, h1.eventually (by simp)] with Y hY hd i x t ht V
  have h3 : HasFDerivAt (PhiC α z J) (fderiv ℂ (PhiC α z J) Y) (Y + (0:ℂ) • V) := by
    rw [zero_smul, add_zero]; exact (hd.differentiableAt (by simp)).hasFDerivAt
  have h4 : HasDerivAt (fun s : ℂ => Y + s • V) V 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).smul_const V).const_add Y
  have h5 : HasDerivAt (fun s : ℂ => PhiC α z J (Y + s • V)) (fderiv ℂ (PhiC α z J) Y V) 0 :=
    HasFDerivAt.comp_hasDerivAt (0:ℂ) (f := fun s : ℂ => Y + s • V) h3 h4
  let A : TabC J →L[ℂ] ℂ := (evalCLM ℂ x).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin J => (ℝ →ᵇ ℂ)) i)
  have h6 : HasDerivAt (fun s : ℂ => PhiC α z J (Y + s • V) i x) (fderiv ℂ (PhiC α z J) Y V i x) 0 :=
    A.hasFDerivAt.comp_hasDerivAt (0:ℂ) h5
  have h7 : HasDerivAt (fun s : ℂ => gC α z (i+1) (Y i x + s * V i x))
      ((fl (wt₁ α (i+1) z) (wt₂ α (i+1) z) t : ℝ) * V i x) 0 := by
    have h8 : HasDerivAt (fun s : ℂ => Y i x + s * V i x) (V i x) 0 := by
      simpa using ((hasDerivAt_id (0:ℂ)).mul_const (V i x)).const_add (Y i x)
    have h9 : HasDerivAt (gC α z (i+1)) (fl (wt₁ α (i+1) z) (wt₂ α (i+1) z) t : ℝ) (Y i x + 0 * V i x) := by
      rw [zero_mul, add_zero, ht]; exact gC_deriv α z (i+1) t
    exact HasDerivAt.comp (h₂ := gC α z (i+1)) (h := fun s : ℂ => Y i x + s * V i x) (0:ℂ) h9 h8
  refine h6.unique (h7.congr_of_eventuallyEq ?_)
  have h9 : ContinuousAt (fun s : ℂ => Y + s • V) 0 := h4.continuousAt
  have h10 : Y + (0:ℂ) • V ∈ Metric.ball (0 : TabC J) r := by rw [zero_smul, add_zero]; exact hY
  filter_upwards [h9.eventually (Metric.isOpen_ball.mem_nhds h10)] with s hs
  exact h2 _ (mem_ball_zero_iff.1 hs) i x

/-! ### The linear equation on complex functions -/

section Linear
variable (hC : Complete α J) (b z : ℝ)

/-- Multiplication by the fillings q_j(x; b). -/
def mulQ (α b z : ℝ) (V : TabC J) : TabC J := fun i => ofB (qE α b z (i+1)) * V i

theorem mulQ_apply (V : TabC J) (i : Fin J) (x : ℝ) :
    mulQ α b z V i x = (qP α z (i+1) (lE α b z (i+1) x) : ℝ) * V i x := by
  change ((qE α b z (i+1) x : ℝ) : ℂ) * V i x = _
  rw [qE_apply α b z (by omega)]

include hC

/-- The real and the imaginary part of v = 𝒦(q v) + f. -/
theorem parts {V f : TabC J} (h : V = KC α J (mulQ α b z V) + f) : ∀ j, 1 ≤ j → j ≤ J → ∀ x,
    reB (rowC j V) x = reB (rowC j f) x + KP α J (fun i y => qP α z i (lE α b z i y) * reB (rowC i V) y) j x ∧
      imB (rowC j V) x = imB (rowC j f) x + KP α J (fun i y => qP α z i (lE α b z i y) * imB (rowC i V) y) j x := by
  intro j h1 h2 x
  obtain ⟨i, rfl⟩ : ∃ i : Fin J, j = i + 1 := ⟨⟨j-1, by omega⟩, by simp; omega⟩
  have h3 : V i x = KPc α J (fun j y => (qP α z j (lE α b z j y) : ℝ) * rowC j V y) (i+1) x + f i x := by
    have h4 : V i x = KC α J (mulQ α b z V) i x + f i x := by nth_rewrite 1 [h]; rfl
    rw [h4, KC_apply hC.isLen _ i (fun l y => ?_) x]
    rw [mulQ_apply, rowC_succ]
  rw [rowC_succ, rowC_succ, reB_apply, imB_apply, h3]
  constructor
  · rw [Complex.add_re, add_comm]
    congr 1
    change KP α J (fun i y => (((qP α z i (lE α b z i y) : ℝ) : ℂ) * rowC i V y).re) (i+1) x = _
    simp only [Complex.re_ofReal_mul]
    rfl
  · rw [Complex.add_im, add_comm]
    congr 1
    change KP α J (fun i y => (((qP α z i (lE α b z i y) : ℝ) : ℂ) * rowC i V y).im) (i+1) x = _
    simp only [Complex.im_ofReal_mul]
    rfl

/-- **Lemma 4.5 on complex functions**: for every real b the equation v = 𝒦(q v) + f has at most one bounded continuous
solution. -/
theorem lin_unique {V V' f : TabC J} (h : V = KC α J (mulQ α b z V) + f) (h' : V' = KC α J (mulQ α b z V') + f) : V = V' := by
  obtain ⟨u, -, h1, -⟩ := lin_response hC b z fun j => reB (rowC j f)
  obtain ⟨w, -, h2, -⟩ := lin_response hC b z fun j => imB (rowC j f)
  have p := parts hC b z h
  have p' := parts hC b z h'
  funext i
  ext x
  have hj1 : 1 ≤ (i:ℕ)+1 := by omega
  have hj2 : (i:ℕ)+1 ≤ J := i.2
  have r1 := (h1 _ (fun j a b x => (p j a b x).1) _ hj1 hj2).trans (h1 _ (fun j a b x => (p' j a b x).1) _ hj1 hj2).symm
  have r2 := (h2 _ (fun j a b x => (p j a b x).2) _ hj1 hj2).trans (h2 _ (fun j a b x => (p' j a b x).2) _ hj1 hj2).symm
  rw [rowC_succ, rowC_succ] at r1 r2
  exact Complex.ext (congrArg (fun g : ℝ →ᵇ ℝ => g x) r1) (congrArg (fun g : ℝ →ᵇ ℝ => g x) r2)

/-- For every real b the equation v = 𝒦(q v) + f has a bounded continuous solution. -/
theorem lin_exists (f : TabC J) : ∃ V : TabC J, V = KC α J (mulQ α b z V) + f := by
  obtain ⟨u, h1, -, -⟩ := lin_response hC b z fun j => reB (rowC j f)
  obtain ⟨w, h2, -, -⟩ := lin_response hC b z fun j => imB (rowC j f)
  refine ⟨fun i => ofB (u (i+1)) + Complex.I • ofB (w (i+1)), ?_⟩
  funext i
  ext x
  have hj1 : 1 ≤ (i:ℕ)+1 := by omega
  have hj2 : (i:ℕ)+1 ≤ J := i.2
  have e : (KC α J (mulQ α b z fun i => ofB (u (i+1)) + Complex.I • ofB (w (i+1)))) i x =
      KPc α J (fun j y => (qP α z j (lE α b z j y) : ℝ) * (u j y + Complex.I * w j y)) (i+1) x :=
    KC_apply hC.isLen _ i (fun l y => by rw [mulQ_apply]; rfl) x
  change (u (i+1) x : ℂ) + Complex.I * w (i+1) x =
    (KC α J (mulQ α b z fun i => ofB (u (i+1)) + Complex.I • ofB (w (i+1)))) i x + f i x
  rw [e]
  have h3 := h1 _ hj1 hj2 x
  have h4 := h2 _ hj1 hj2 x
  rw [rowC_succ] at h3 h4
  apply Complex.ext
  · rw [Complex.add_re, Complex.add_re, add_comm (KPc _ _ _ _ _).re]
    change (u (i+1) x : ℂ).re + _ = (f i x).re +
      KP α J (fun j y => (((qP α z j (lE α b z j y) : ℝ) : ℂ) * (u j y + Complex.I * w j y)).re) (i+1) x
    simp only [Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, add_zero]
    exact h3
  · rw [Complex.add_im, Complex.add_im, add_comm (KPc _ _ _ _ _).im]
    change (u (i+1) x : ℂ).im + _ = (f i x).im +
      KP α J (fun j y => (((qP α z j (lE α b z j y) : ℝ) : ℂ) * (u j y + Complex.I * w j y)).im) (i+1) x
    simp only [Complex.im_ofReal_mul, Complex.add_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re, zero_add]
    exact h4

end Linear

/-! ### The solution near b = 0 -/

section Curve
variable (hC : Complete α J) (z : ℝ)

/-- b ↦ l(b) - l⁰. -/
def wC (α z : ℝ) (J : ℕ) (b : ℝ) : TabC J := fun i => ofB (dev α b z (i+1)).fn

theorem wC_apply (b : ℝ) (i : Fin J) (x : ℝ) : wC α z J b i x = ((dev α b z (i+1)).fn x : ℝ) := rfl

/-- The source 4π sin(πα) e₁ s_α. -/
def srcC (h : 0 < α) (J : ℕ) : TabC J := fun i => if (i:ℕ) = 0 then ((4 * π * Real.sin (π*α) : ℝ) : ℂ) • ofB (srcE h).fn else 0

/-- f ↦ (s_α * f_1)(0). -/
def ellC (α : ℝ) (J : ℕ) : TabC J →L[ℂ] ℂ := (evalCLM ℂ 0).comp ((cvC (sM α)).comp (rowC 1))

theorem ellC_apply (Y : TabC J) : ellC α J Y = cvC (sM α) (rowC 1 Y) 0 := rfl

theorem cvC_ofB (ν : Measure ℝ) [IsFiniteMeasure ν] (f : ℝ →ᵇ ℝ) : cvC ν (ofB f) = ofB (cvB ν f) := by
  ext x; exact integral_ofReal

include hC

theorem wC_tendsto : Tendsto (wC α z J) (𝓝 0) (𝓝 0) := by
  have h0 := hC.pos
  have h := hC.le_half
  have h1 : ∀ b, ‖wC α z J b‖ ≤ 4 * π * Real.sin (π * α) * |b| * bdC α := by
    intro b
    refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (dev_norm h0 h b z 1))).2 fun i => ?_
    refine le_trans ((norm_le (norm_nonneg _)).2 fun x => ?_) (dev_norm h0 h b z (i+1))
    rw [wC_apply, Complex.norm_real]
    exact (dev α b z (i+1)).abs_le_norm x
  refine squeeze_zero_norm h1 ?_
  have h2 : Continuous fun b : ℝ => 4 * π * Real.sin (π * α) * |b| * bdC α := by fun_prop
  exact h2.tendsto' 0 0 (by simp)

theorem dev_eq (b : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) (x : ℝ) : (dev α b z j).fn x =
    (if j = 1 then ampl α b * sP α x else 0) + KP α J (fun i y => phi (wt₁ α i z) (wt₂ α i z) ((dev α b z i).fn y)) j x := by
  have hL := hC.isLen
  have hN : (j:ℕ∞) ≤ J := by exact_mod_cast h2
  have h3 := lE_eq hL.pos hL.le_half b z h1 (by rw [← hL.eq_len]; exact hN) x
  rw [← hL.eq_len, KP_KB hL h1 hN, lE_apply] at h3
  have h4 : KB α J (hE α b z) j = KB α J (fun i => const ℝ ((row α i).refH z)) j +
      KB α J (fun i => phiB (wt_wt α i z) (dev α b z i).fn) j := KB_add _ _ j
  rw [h4, add_apply, KB_const hL z h1 hN, const_apply] at h3
  have h5 := KP_KB hL h1 hN (fun i => phiB (wt_wt α i z) (dev α b z i).fn) x
  change KP α J (fun i y => phi (wt₁ α i z) (wt₂ α i z) ((dev α b z i).fn y)) j x = _ at h5
  rw [h5]
  linarith

theorem KP_zero_fun {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) (x : ℝ) : KP α J (fun _ _ => 0) j x = 0 := by
  have hN : (j:ℕ∞) ≤ J := by exact_mod_cast h2
  have h := KP_KB hC.isLen h1 hN (fun _ => (0 : ℝ →ᵇ ℝ)) x
  have h3 : KB α J (fun _ => (0 : ℝ →ᵇ ℝ)) j = 0 := by
    have := KB_sub (α := α) (N := J) (fun _ => (0 : ℝ →ᵇ ℝ)) (fun _ => 0) j
    simpa using this
  rw [h3] at h
  exact h

theorem KPc_real {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) (f : ℕ → ℝ → ℝ) (x : ℝ) :
    KPc α J (fun i y => (f i y : ℂ)) j x = (KP α J f j x : ℝ) := by
  apply Complex.ext
  · rfl
  · change KP α J (fun _ _ => 0) j x = 0
    exact KP_zero_fun hC h1 h2 x

/-- Near b = 0 the curve solves w = 𝒦Φ(w) + 4π b sin(πα) e₁ s_α. -/
theorem wC_eq : ∀ᶠ b in 𝓝 (0:ℝ), wC α z J b = KC α J (PhiC α z J (wC α z J b)) + (b:ℂ) • srcC hC.pos J := by
  obtain ⟨r, hr, -, h2⟩ := PhiC_spec α z J
  filter_upwards [(wC_tendsto hC z).eventually (Metric.ball_mem_nhds _ hr)] with b hb
  funext i
  ext x
  have hj1 : 1 ≤ (i:ℕ)+1 := by omega
  have hj2 : (i:ℕ)+1 ≤ J := i.2
  have h3 : KC α J (PhiC α z J (wC α z J b)) i x =
      KPc α J (fun j y => (phi (wt₁ α j z) (wt₂ α j z) ((dev α b z j).fn y) : ℝ)) (i+1) x :=
    KC_apply hC.isLen _ i (fun l y => by rw [h2 _ (mem_ball_zero_iff.1 hb), wC_apply, gC_ofReal]) x
  change _ = KC α J (PhiC α z J (wC α z J b)) i x + (b:ℂ) * srcC hC.pos J i x
  rw [h3, KPc_real hC hj1 hj2, wC_apply, dev_eq hC z b hj1 hj2 x]
  unfold srcC
  by_cases hi : (i:ℕ) = 0
  · rw [ite_eq_left (by omega), ite_eq_left hi]
    change _ = _ + (b:ℂ) * (((4 * π * Real.sin (π*α) : ℝ) : ℂ) * ((srcE hC.pos).fn x : ℝ))
    rw [srcE_fn]
    unfold ampl
    push_cast; ring_nf
  · rw [ite_eq_right (by omega), ite_eq_right hi]
    change _ = _ + (b:ℂ) * 0
    rw [mul_zero, add_zero, zero_add]

/-- (s_α * h_1)(0) = P + b e_* near b = 0. -/
theorem value_P : ∀ᶠ b in 𝓝 (0:ℝ), (Real.log (2 * Real.cosh (z/2)) : ℝ) + ellC α J (PhiC α z J (wC α z J b)) =
    ((Pr α b z + b * eStar α : ℝ) : ℂ) := by
  obtain ⟨r, hr, -, h2⟩ := PhiC_spec α z J
  filter_upwards [(wC_tendsto hC z).eventually (Metric.ball_mem_nhds _ hr)] with b hb
  have h3 : rowC 1 (PhiC α z J (wC α z J b)) = ofB (phiB (wt_wt α 1 z) (dev α b z 1).fn) := by
    ext y
    rw [rowC_of _ le_rfl hC.one_le, h2 _ (mem_ball_zero_iff.1 hb), wC_apply, gC_ofReal]
    rfl
  have h4 : conv (sP α) (hE α b z 1) 0 =
      Real.log (2 * Real.cosh (z/2)) + cvB (sM α) (phiB (wt_wt α 1 z) (dev α b z 1).fn) 0 := by
    rw [conv_sP hC.pos, ← zero_temperature_first hC.pos z, hP_eq α z le_rfl, sub_self, phi_zero, add_zero]
    have h5 := conv_sP hC.pos (const ℝ ((row α 1).refH z)) 0
    change conv (sP α) (fun _ => (row α 1).refH z) 0 = _ at h5
    rw [h5, ← add_apply, ← map_add]
    rfl
  rw [ellC_apply, h3, cvC_ofB, ofB_apply, Pr_eq, h4]
  push_cast; ring

/-- The operator 𝒦 and the nonlinearity of a finite table at b = 0. -/
theorem closed : Taylor.Closed (KC α J) (PhiC α z J) := by
  obtain ⟨r, hr, h1, h2⟩ := PhiC_spec α z J
  have hd : ∀ j, dev α 0 z j = 0 := fun j => norm_le_zero_iff.1 (by
    have h := dev_norm hC.pos hC.le_half 0 z j
    rwa [abs_zero, mul_zero, zero_mul] at h)
  have h3 : ∀ V, fderiv ℂ (PhiC α z J) 0 V = mulQ α 0 z V := by
    intro V
    funext i
    ext x
    rw [(PhiC_deriv α z J).self_of_nhds i x 0 rfl V, mulQ_apply, lE_apply, hd, qP_shift α z (by omega)]
    rfl
  refine ⟨h1, ?_, ?_⟩
  · funext i
    ext x
    rw [h2 0 (by rw [norm_zero]; exact hr)]
    have h4 := gC_ofReal α z (i+1) 0
    rw [phi_zero, Complex.ofReal_zero] at h4
    exact h4
  · simp only [h3]
    constructor
    · intro V V' h
      refine lin_unique hC 0 z (f := V - KC α J (mulQ α 0 z V)) (by abel) ?_
      change V - KC α J (mulQ α 0 z V) = V' - KC α J (mulQ α 0 z V') at h
      rw [h]; abel
    · intro f
      obtain ⟨V, hV⟩ := lin_exists hC 0 z f
      refine ⟨V, ?_⟩
      change V - KC α J (mulQ α 0 z V) = f
      nth_rewrite 1 [hV]; abel

/-- **The response of the free energy** (08_easyplane.tex:317-325) near b = 0: if f = iπ a^{(k)}(x₀ - ·), the solution of
u = 𝒦(q u) + f satisfies (s_α * q_1u_1)(0) = iπ (f_{D_k}(x₀) + (s_α * r'_1)(x₀)). -/
theorem value_f {k : ℕ} (h2 : k ≤ J) (x₀ : ℝ) {f : TabC J}
    (hf : ∀ i x, f i x = Complex.I * π * (aker α k (i+1) (x₀ - x) : ℝ)) : ∀ᶠ b in 𝓝 (0:ℝ), ∃ U : TabC J,
      U = KC α J (fderiv ℂ (PhiC α z J) (wC α z J b) U) + f ∧
      ellC α J (fderiv ℂ (PhiC α z J) (wC α z J b) U) =
        Complex.I * π * ((fDf α (fun j => (hole α b z j).fn) k x₀ - conv (sP α) (KK2 α (row α k).d) x₀ : ℝ) : ℂ) := by
  filter_upwards [(wC_tendsto hC z).eventually (PhiC_deriv α z J)] with b hb
  have h3 : ∀ V, fderiv ℂ (PhiC α z J) (wC α z J b) V = mulQ α b z V := by
    intro V
    funext i
    ext x
    rw [hb i x _ (wC_apply z b i x) V, mulQ_apply, lE_apply, qP_shift α z (by omega)]
  obtain ⟨u, h4, -, h5⟩ := pair_response hC b z h2 x₀
  simp only [h3]
  have h6 : ∀ (i : Fin J) y, mulQ α b z (fun i => (Complex.I * π) • ofB (u (i+1))) i y =
      (Complex.I * π) * ((qP α z (i+1) (lE α b z (i+1) y) * u (i+1) y : ℝ) : ℂ) := fun i y => by
    rw [mulQ_apply]
    change _ * ((Complex.I * π) * (u (i+1) y : ℂ)) = _
    push_cast; ring
  refine ⟨fun i => (Complex.I * π) • ofB (u (i+1)), ?_, ?_⟩
  · have h7 : mulQ α b z (fun i => (Complex.I * π) • ofB (u (i+1))) =
        (Complex.I * π) • mulQ α b z (fun i : Fin J => ofB (u (i+1))) := by
      funext i
      ext y
      rw [h6]
      change _ = (Complex.I * π) * mulQ α b z (fun i : Fin J => ofB (u (i+1))) i y
      rw [mulQ_apply]
      change _ = (Complex.I * π) * (_ * (u (i+1) y : ℂ))
      push_cast; ring
    rw [h7, map_smul]
    funext i
    ext x
    have hj1 : 1 ≤ (i:ℕ)+1 := by omega
    have hj2 : (i:ℕ)+1 ≤ J := i.2
    change (Complex.I * π) * (u (i+1) x : ℂ) =
      (Complex.I * π) * KC α J (mulQ α b z (fun i : Fin J => ofB (u (i+1)))) i x + f i x
    have h8 : KC α J (mulQ α b z (fun i : Fin J => ofB (u (i+1)))) i x =
        KPc α J (fun j y => ((qP α z j (lE α b z j y) * u j y : ℝ) : ℂ)) (i+1) x :=
      KC_apply hC.isLen _ i (fun l y => by rw [mulQ_apply]; push_cast; rfl) x
    rw [h8, KPc_real hC hj1 hj2, hf, h4 _ hj1 hj2 x]
    push_cast; ring
  · have h7 : rowC 1 (mulQ α b z (fun i : Fin J => (Complex.I * π) • ofB (u (i+1)))) =
        (Complex.I * π) • ofB (qE α b z 1 * u 1) := by
      ext y
      rw [rowC_of _ le_rfl hC.one_le, h6]
      change _ = (Complex.I * π) * ((qE α b z 1 y * u 1 y : ℝ) : ℂ)
      rw [qE_apply α b z le_rfl]
    rw [ellC_apply, h7, map_smul, cvC_ofB]
    change (Complex.I * π) * ((cvB (sM α) (qE α b z 1 * u 1) 0 : ℝ) : ℂ) = _
    rw [← conv_sP hC.pos, h5, add_sub_cancel_left]
    congr 3
    funext y
    change qE α b z 1 y * u 1 y = _
    rw [qE_apply α b z le_rfl]

end Curve

#print axioms Taylor.Closed.exists_value
#print axioms KC_apply
#print axioms exists_super
#print axioms lin_unique
#print axioms closed
#print axioms value_P
#print axioms value_f
end XXZ.AnnalsGibbs.TBA.Plane.Tay
end
