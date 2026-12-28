import AnnalsGibbs.ClaudeTBAGradL
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
(5.2) of 09_segments.tex, the weak derivatives and Δ V = 2πμ at Δ = 1.  By Fubini both identities reduce to one source.  On almost
every line through the plane in the direction of the derivative the kernel is continuously differentiable, which gives the first
order identity by parts.  In polar coordinates around the source z·∇g/|z|² r dr dφ = ∂_r g dr dφ, whose integral is -2π g(w').
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Lim
open scoped LogQuad

/-- The Laplacian ∂₁²g + ∂₂²g of a function on ℝ × ℝ. -/
def lap (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  fderiv ℝ (fun q => fderiv ℝ g q (1, 0)) q (1, 0) + fderiv ℝ (fun q => fderiv ℝ g q (0, 1)) q (0, 1)

namespace Grad

/-! ### Reduction to one source -/

section Fubini
variable {Y : Type*} [MeasurableSpace Y] {k : ℝ × ℝ → Y → ℝ} {φ : ℝ × ℝ → ℝ}

theorem supp_box (hc : HasCompactSupport φ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ q, q ∉ Icc (-R) R ×ˢ Icc (-R) R → φ q = 0 := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  refine ⟨max R 0, le_max_right _ _, fun q hq => ?_⟩
  by_contra h
  have h1 := hR (subset_tsupport φ h)
  rw [mem_closedBall_zero_iff] at h1
  have h2 := h1.trans (le_max_left R 0)
  exact hq ⟨abs_le.1 ((norm_fst_le q).trans h2), abs_le.1 ((norm_snd_le q).trans h2)⟩

/-- The kernel times a test function in L¹, uniformly in the source. -/
theorem Unif.test_le (hk : Unif box k) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ y, ∫⁻ q, ‖k q y * φ q‖ₑ ≤ M := by
  obtain ⟨R, -, hR⟩ := supp_box hc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hφ
  obtain ⟨M, hM, hM'⟩ := hk.unif 1 le_rfl one_lt_two R
  refine ⟨M * ENNReal.ofReal C, ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top, fun y => ?_⟩
  have hs : MeasurableSet (Icc (-R) R ×ˢ Icc (-R) R : Set (ℝ × ℝ)) := measurableSet_Icc.prod measurableSet_Icc
  have h1 : ∫⁻ q, ‖k q y * φ q‖ₑ = ∫⁻ q in Icc (-R) R ×ˢ Icc (-R) R, ‖k q y * φ q‖ₑ := by
    refine (setLIntegral_eq_of_support_subset ?_).symm
    intro q hq
    by_contra h
    refine hq ?_
    change ‖k q y * φ q‖ₑ = 0
    rw [hR q h, mul_zero, eNorm_zero]
  rw [h1, ← box_eq]
  calc ∫⁻ q, ‖k q y * φ q‖ₑ ∂(box R) ≤ ∫⁻ q, ENNReal.ofReal |k q y| ^ (1:ℝ) * ENNReal.ofReal C ∂(box R) := by
        refine lintegral_mono fun q => ?_
        rw [eNorm_mul, ENNReal.rpow_one, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
        exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hC q))
    _ ≤ M * ENNReal.ofReal C := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' (hM' y) le_rfl

theorem Unif.test_meas (hk : Unif box k) (hφ : Continuous φ) : Measurable fun s : (ℝ × ℝ) × Y => k s.1 s.2 * φ s.1 :=
  hk.meas.mul (hφ.measurable.comp measurable_fst)

theorem Unif.test_src (hk : Unif box k) (hφ : Continuous φ) (hc : HasCompactSupport φ) (y : Y) :
    Integrable (fun q => k q y * φ q) := by
  obtain ⟨M, hM, hM'⟩ := hk.test_le hφ hc
  refine ⟨((hk.test_meas hφ).comp measurable_prodMk_right).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  exact (hM' y).trans_lt hM.lt_top

theorem Unif.test_prod (hk : Unif box k) (hφ : Continuous φ) (hc : HasCompactSupport φ) (μ : Measure Y) [IsFiniteMeasure μ] :
    Integrable (fun s : (ℝ × ℝ) × Y => k s.1 s.2 * φ s.1) ((volume : Measure (ℝ × ℝ)).prod μ) := by
  obtain ⟨M, hM, hM'⟩ := hk.test_le hφ hc
  refine ⟨(hk.test_meas hφ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm' _ (hk.test_meas hφ).eNorm]
  refine ((lintegral_mono hM').trans_eq (lintegral_const _)).trans_lt ?_
  exact ENNReal.mul_lt_top hM.lt_top (measure_lt_top _ _)

/-- Fubini for the potential against a test function. -/
theorem Unif.fubini (hk : Unif box k) (hφ : Continuous φ) (hc : HasCompactSupport φ) (μ : Measure Y) [IsFiniteMeasure μ] :
    Integrable (fun q => (∫ y, k q y ∂μ) * φ q) ∧ Integrable (fun y => ∫ q, k q y * φ q) μ ∧
      ∫ q, (∫ y, k q y ∂μ) * φ q = ∫ y, (∫ q, k q y * φ q) ∂μ := by
  have h1 := hk.test_prod hφ hc μ
  have h2 : ∀ q, ∫ y, k q y * φ q ∂μ = (∫ y, k q y ∂μ) * φ q := fun q => integral_mul_const _ _
  refine ⟨h1.integral_prod_left.congr (ae_of_all _ h2), h1.integral_prod_right, ?_⟩
  rw [← integral_integral_swap (f := fun q y => k q y * φ q) h1]
  exact integral_congr_ae (ae_of_all _ fun q => (h2 q).symm)

variable {k₁ k₂ : ℝ × ℝ → Y → ℝ}

/-- A first order identity for every source gives the identity for the integrals against a measure. -/
theorem weak_of_source (hk : Unif box k) (hk₁ : Unif box k₁) {φ ψ : ℝ × ℝ → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (h : ∀ y, ∫ q, k q y * φ q = -∫ q, k₁ q y * ψ q)
    (μ : Measure Y) [IsFiniteMeasure μ] : ∫ q, (∫ y, k q y ∂μ) * φ q = -∫ q, (∫ y, k₁ q y ∂μ) * ψ q := by
  rw [(hk.fubini hφ hφc μ).2.2, (hk₁.fubini hψ hψc μ).2.2, ← integral_neg]
  exact integral_congr_ae (ae_of_all _ h)

theorem test_deriv {g : ℝ × ℝ → ℝ} {n m : WithTop ℕ∞} (hg : ContDiff ℝ n g) (hn : m + 1 ≤ n) (v : ℝ × ℝ) :
    ContDiff ℝ m fun q => fderiv ℝ g q v := (hg.fderiv_right hn).clm_apply contDiff_const

/-- The Laplacian of the potential from the weak derivatives and the identity ∫ (k₁ ∂₁g + k₂ ∂₂g) = -2π G(y) for every source. -/
theorem lap_of_source (hk : Unif box k) (hk₁ : Unif box k₁) (hk₂ : Unif box k₂)
    (h₁ : ∀ (y : Y) (φ : ℝ × ℝ → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ q, k q y * fderiv ℝ φ q (1, 0) = -∫ q, k₁ q y * φ q)
    (h₂ : ∀ (y : Y) (φ : ℝ × ℝ → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ q, k q y * fderiv ℝ φ q (0, 1) = -∫ q, k₂ q y * φ q)
    {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) {G : Y → ℝ}
    (h : ∀ y, ∫ q, (k₁ q y * fderiv ℝ g q (1, 0) + k₂ q y * fderiv ℝ g q (0, 1)) = -(2 * π * G y))
    (μ : Measure Y) [IsFiniteMeasure μ] : Integrable G μ ∧ ∫ q, (∫ y, k q y ∂μ) * lap g q = 2 * π * ∫ y, G y ∂μ := by
  have d1 : ContDiff ℝ 1 fun q => fderiv ℝ g q (1, 0) := test_deriv hg (by norm_num) _
  have d2 : ContDiff ℝ 1 fun q => fderiv ℝ g q (0, 1) := test_deriv hg (by norm_num) _
  have c1 : HasCompactSupport fun q => fderiv ℝ g q (1, 0) := hc.fderiv_apply ℝ _
  have c2 : HasCompactSupport fun q => fderiv ℝ g q (0, 1) := hc.fderiv_apply ℝ _
  have dd1 : Continuous fun q => fderiv ℝ (fun q => fderiv ℝ g q (1, 0)) q (1, 0) :=
    (test_deriv (m := 0) d1 (by norm_num) _).continuous
  have dd2 : Continuous fun q => fderiv ℝ (fun q => fderiv ℝ g q (0, 1)) q (0, 1) :=
    (test_deriv (m := 0) d2 (by norm_num) _).continuous
  have cc1 : HasCompactSupport fun q => fderiv ℝ (fun q => fderiv ℝ g q (1, 0)) q (1, 0) := c1.fderiv_apply ℝ _
  have cc2 : HasCompactSupport fun q => fderiv ℝ (fun q => fderiv ℝ g q (0, 1)) q (0, 1) := c2.fderiv_apply ℝ _
  have f1 := hk₁.fubini d1.continuous c1 μ
  have f2 := hk₂.fubini d2.continuous c2 μ
  have e1 := weak_of_source hk hk₁ dd1 cc1 d1.continuous c1 (fun y => h₁ y _ d1 c1) μ
  have e2 := weak_of_source hk hk₂ dd2 cc2 d2.continuous c2 (fun y => h₂ y _ d2 c2) μ
  have e3 : ∀ y, (∫ q, k₁ q y * fderiv ℝ g q (1, 0)) + (∫ q, k₂ q y * fderiv ℝ g q (0, 1)) = -(2 * π * G y) := fun y => by
    rw [← h y, integral_add (hk₁.test_src d1.continuous c1 y) (hk₂.test_src d2.continuous c2 y)]
  have i3 : Integrable (fun y => -(2 * π * G y)) μ := (f1.2.1.add f2.2.1).congr (ae_of_all _ e3)
  constructor
  · refine (i3.const_mul (-(2 * π)⁻¹)).congr (ae_of_all _ fun y => ?_)
    have := Real.pi_ne_zero
    change -(2 * π)⁻¹ * -(2 * π * G y) = G y
    field_simp
  · unfold lap
    simp only [mul_add]
    rw [integral_add (hk.fubini dd1 cc1 μ).1 (hk.fubini dd2 cc2 μ).1, e1, e2, f1.2.2, f2.2.2, ← neg_add,
      ← integral_add f1.2.1 f2.2.1, integral_congr_ae (ae_of_all _ e3), integral_neg, neg_neg, integral_const_mul]

end Fubini

/-! ### Integration by parts on almost every line -/

section Parts
variable {f f' g : ℝ × ℝ → ℝ}

/-- Integration by parts on one line. -/
theorem parts_line {u u' v v' : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : Continuous u') (hv : ∀ x, HasDerivAt v (v' x) x)
    (hv' : Continuous v') (hc : HasCompactSupport v) : ∫ x, u x * v' x = -∫ x, u' x * v x := by
  have cu : Continuous u := continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
  have cv : Continuous v := continuous_iff_continuousAt.2 fun x => (hv x).continuousAt
  have hc' : HasCompactSupport v' := by
    have h1 := hc.deriv
    rwa [show deriv v = v' from funext fun x => (hv x).deriv] at h1
  exact integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hu x) (fun x _ => hv x)
    ((cu.mul hv').integrable_of_hasCompactSupport hc'.mul_left) ((hu'.mul cv).integrable_of_hasCompactSupport hc.mul_left)
    ((cu.mul cv).integrable_of_hasCompactSupport hc.mul_left)

theorem slice₁ (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (u : ℝ) :
    (∀ x, HasDerivAt (fun x => g (x, u)) (fderiv ℝ g (x, u) (1, 0)) x) ∧ (Continuous fun x => fderiv ℝ g (x, u) (1, 0)) ∧
      HasCompactSupport fun x => g (x, u) := by
  refine ⟨fun x => ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun x : ℝ => (x, u)) ((1:ℝ), (0:ℝ)) x := (hasDerivAt_id x).prodMk (hasDerivAt_const x u)
    exact ((hg.differentiable one_ne_zero) (x, u)).hasFDerivAt.comp_hasDerivAt x h1
  · exact (test_deriv (m := 0) hg (by norm_num) _).continuous.comp (by fun_prop : Continuous fun x : ℝ => (x, u))
  · obtain ⟨R, -, hR⟩ := supp_box hc
    exact HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun x hx => hR _ fun h => hx h.1

theorem slice₂ (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (x : ℝ) :
    (∀ u, HasDerivAt (fun u => g (x, u)) (fderiv ℝ g (x, u) (0, 1)) u) ∧ (Continuous fun u => fderiv ℝ g (x, u) (0, 1)) ∧
      HasCompactSupport fun u => g (x, u) := by
  refine ⟨fun u => ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun u : ℝ => (x, u)) ((0:ℝ), (1:ℝ)) u := (hasDerivAt_const u x).prodMk (hasDerivAt_id u)
    exact ((hg.differentiable one_ne_zero) (x, u)).hasFDerivAt.comp_hasDerivAt u h1
  · exact (test_deriv (m := 0) hg (by norm_num) _).continuous.comp (by fun_prop : Continuous fun u : ℝ => (x, u))
  · obtain ⟨R, -, hR⟩ := supp_box hc
    exact HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun u hu => hR _ fun h => hu h.2

/-- Weak derivative in the first variable of a function that is differentiable on almost every horizontal line. -/
theorem parts₁ (h : ∀ᵐ u : ℝ, (∀ x, HasDerivAt (fun x => f (x, u)) (f' (x, u)) x) ∧ Continuous fun x => f' (x, u))
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (i1 : Integrable fun q => f q * fderiv ℝ g q (1, 0))
    (i2 : Integrable fun q => f' q * g q) : ∫ q, f q * fderiv ℝ g q (1, 0) = -∫ q, f' q * g q := by
  rw [Measure.volume_eq_prod] at i1 i2 ⊢
  rw [integral_prod_symm _ i1, integral_prod_symm _ i2, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [h] with u hu
  obtain ⟨s1, s2, s3⟩ := slice₁ hg hc u
  exact parts_line hu.1 hu.2 s1 s2 s3

/-- Weak derivative in the second variable of a function that is differentiable on almost every vertical line. -/
theorem parts₂ (h : ∀ᵐ x : ℝ, (∀ u, HasDerivAt (fun u => f (x, u)) (f' (x, u)) u) ∧ Continuous fun u => f' (x, u))
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (i1 : Integrable fun q => f q * fderiv ℝ g q (0, 1))
    (i2 : Integrable fun q => f' q * g q) : ∫ q, f q * fderiv ℝ g q (0, 1) = -∫ q, f' q * g q := by
  rw [Measure.volume_eq_prod] at i1 i2 ⊢
  rw [integral_prod _ i1, integral_prod _ i2, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  obtain ⟨s1, s2, s3⟩ := slice₂ hg hc x
  exact parts_line hx.1 hx.2 s1 s2 s3

end Parts

/-! ### One source in the plane -/

section Source

theorem wL_sub (x u : ℝ) (w' : ℂ) : wL (x, u) - w' = ((x - w'.re : ℝ) : ℂ) + ((u - w'.im : ℝ) : ℂ) * Complex.I := by
  unfold wL
  apply Complex.ext <;> simp

theorem wL_sub_sq (x u : ℝ) (w' : ℂ) : ‖wL (x, u) - w'‖ ^ 2 = (x - w'.re) ^ 2 + (u - w'.im) ^ 2 := by
  rw [wL_sub, Complex.sq_norm, Complex.normSq_add_mul_I]

theorem dL₁_coord (x u : ℝ) (w' : ℂ) : dL₁ (wL (x, u)) w' = (x - w'.re) / ((x - w'.re) ^ 2 + (u - w'.im) ^ 2) := by
  change (wL (x, u) - w').re / ‖wL (x, u) - w'‖ ^ 2 = _
  rw [wL_sub_sq, wL_sub]
  simp

theorem dL₂_coord (x u : ℝ) (w' : ℂ) : dL₂ (wL (x, u)) w' = (u - w'.im) / ((x - w'.re) ^ 2 + (u - w'.im) ^ 2) := by
  change (wL (x, u) - w').im / ‖wL (x, u) - w'‖ ^ 2 = _
  rw [wL_sub_sq, wL_sub]
  simp

theorem ker_coord (x u : ℝ) (w' : ℂ) : LogQuad.kerInf (wL (x, u)) w' =
    Real.log (((x - w'.re) ^ 2 + (u - w'.im) ^ 2) / 4) / 2 - Real.log ((1 + ‖w'‖) / 2) := by
  change Real.log ‖(wL (x, u) - w') / 2‖ - Real.log ((1 + ‖w'‖) / 2) = _
  have h1 : ‖(wL (x, u) - w') / 2‖ ^ 2 = ((x - w'.re) ^ 2 + (u - w'.im) ^ 2) / 4 := by
    rw [norm_div, div_pow, wL_sub_sq, Complex.norm_ofNat]; norm_num
  rw [← h1, Real.log_pow]
  push_cast; ring

/-- d/ds ½ log((s² + r²)/4) = s/(s² + r²), r ≠ 0. -/
theorem log_deriv {r : ℝ} (hr : r ≠ 0) (a c s : ℝ) :
    HasDerivAt (fun s => Real.log (((s - a) ^ 2 + r ^ 2) / 4) / 2 - c) ((s - a) / ((s - a) ^ 2 + r ^ 2)) s := by
  have h0 : 0 < (s - a) ^ 2 + r ^ 2 := by positivity
  have h1 : HasDerivAt (fun s => ((s - a) ^ 2 + r ^ 2) / 4) (2 * (s - a) / 4) s := by
    have h2 := ((((hasDerivAt_id s).sub_const a).pow 2).add_const (r ^ 2)).div_const 4
    refine h2.congr_deriv ?_
    simp
  refine (((h1.log (by positivity)).div_const 2).sub_const c).congr_deriv ?_
  field_simp

theorem frac_cont {r : ℝ} (hr : r ≠ 0) (a : ℝ) : Continuous fun s => (s - a) / ((s - a) ^ 2 + r ^ 2) := by
  have h1 : Continuous fun s : ℝ => s - a := by fun_prop
  have h2 : Continuous fun s : ℝ => (s - a) ^ 2 + r ^ 2 := by fun_prop
  exact h1.div h2 fun s => by positivity

variable {g : ℝ × ℝ → ℝ}

theorem src₁ (p : OnePoint ℂ) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    ∫ q, LogQuad.kerInf (wL q) p * fderiv ℝ g q (1, 0) = -∫ q, dL₁ (wL q) p * g q := by
  have i1 := unif_log.test_src (test_deriv (m := 0) hg (by norm_num) (1, 0)).continuous (hc.fderiv_apply ℝ _) p
  have i2 := unif_dL₁.test_src hg.continuous hc p
  refine parts₁ (f := fun q => LogQuad.kerInf (wL q) p) (f' := fun q => dL₁ (wL q) p) ?_ hg hc i1 i2
  induction p using OnePoint.rec with
  | infty => exact ae_of_all _ fun u => ⟨fun x => hasDerivAt_const x _, continuous_const⟩
  | coe w' =>
    filter_upwards [Measure.ae_ne volume w'.im] with u hu
    have hr : u - w'.im ≠ 0 := sub_ne_zero.2 hu
    simp only [ker_coord, dL₁_coord]
    exact ⟨fun x => log_deriv hr _ _ x, frac_cont hr _⟩

theorem src₂ (p : OnePoint ℂ) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    ∫ q, LogQuad.kerInf (wL q) p * fderiv ℝ g q (0, 1) = -∫ q, dL₂ (wL q) p * g q := by
  have i1 := unif_log.test_src (test_deriv (m := 0) hg (by norm_num) (0, 1)).continuous (hc.fderiv_apply ℝ _) p
  have i2 := unif_dL₂.test_src hg.continuous hc p
  refine parts₂ (f := fun q => LogQuad.kerInf (wL q) p) (f' := fun q => dL₂ (wL q) p) ?_ hg hc i1 i2
  induction p using OnePoint.rec with
  | infty => exact ae_of_all _ fun u => ⟨fun x => hasDerivAt_const x _, continuous_const⟩
  | coe w' =>
    filter_upwards [Measure.ae_ne volume w'.re] with x hx
    have hr : x - w'.re ≠ 0 := sub_ne_zero.2 hx
    simp only [ker_coord, dL₂_coord, add_comm ((x - w'.re) ^ 2)]
    exact ⟨fun u => log_deriv hr _ _ u, frac_cont hr _⟩

/-- The radial derivative of g around c. -/
def radD (g : ℝ × ℝ → ℝ) (c p : ℝ × ℝ) : ℝ :=
  fderiv ℝ g (c + (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) (Real.cos p.2, Real.sin p.2)

theorem radD_deriv (hg : ContDiff ℝ 1 g) (c : ℝ × ℝ) (φ r : ℝ) :
    HasDerivAt (fun r => g (c + (r * Real.cos φ, r * Real.sin φ))) (radD g c (r, φ)) r := by
  have h1 : HasDerivAt (fun r : ℝ => c + (r * Real.cos φ, r * Real.sin φ)) (Real.cos φ, Real.sin φ) r := by
    have h2 := ((hasDerivAt_id r).mul_const (Real.cos φ)).prodMk ((hasDerivAt_id r).mul_const (Real.sin φ))
    simp only [one_mul] at h2
    exact h2.const_add c
  exact ((hg.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt r h1

theorem radD_cont (hg : ContDiff ℝ 1 g) (c : ℝ × ℝ) : Continuous (radD g c) := by
  have h1 : Continuous fun p : ℝ × ℝ => fderiv ℝ g (c + (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) :=
    (hg.continuous_fderiv one_ne_zero).comp (by fun_prop)
  exact h1.clm_apply (by fun_prop)

/-- g vanishes at distance r > R₀ from c. -/
theorem rad_supp (hc : HasCompactSupport g) (c : ℝ × ℝ) : ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ r φ : ℝ, R₀ < |r| →
    g (c + (r * Real.cos φ, r * Real.sin φ)) = 0 := by
  obtain ⟨R, hR0, hR⟩ := supp_box hc
  refine ⟨2 * R + |c.1| + |c.2|, by positivity, fun r φ hr => hR _ fun h => ?_⟩
  have a1 : |c.1 + r * Real.cos φ| ≤ R := abs_le.2 h.1
  have a2 : |c.2 + r * Real.sin φ| ≤ R := abs_le.2 h.2
  have b1 : |r * Real.cos φ| ≤ R + |c.1| := by
    have := abs_sub (c.1 + r * Real.cos φ) c.1
    rw [add_sub_cancel_left] at this
    linarith
  have b2 : |r * Real.sin φ| ≤ R + |c.2| := by
    have := abs_sub (c.2 + r * Real.sin φ) c.2
    rw [add_sub_cancel_left] at this
    linarith
  have h1 : |r| ≤ |r * Real.cos φ| + |r * Real.sin φ| := by
    rw [abs_mul, abs_mul, ← mul_add]
    refine le_mul_of_one_le_right (abs_nonneg r) ?_
    have e := Real.sin_sq_add_cos_sq φ
    rw [← sq_abs (Real.sin φ), ← sq_abs (Real.cos φ)] at e
    nlinarith [abs_nonneg (Real.sin φ), abs_nonneg (Real.cos φ), Real.abs_sin_le_one φ, Real.abs_cos_le_one φ]
  linarith

theorem radD_supp (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (c : ℝ × ℝ) : ∃ R₀ : ℝ, 0 ≤ R₀ ∧
    ∀ p : ℝ × ℝ, R₀ < |p.1| → radD g c p = 0 := by
  obtain ⟨R₀, h0, h⟩ := rad_supp hc c
  refine ⟨R₀, h0, fun p hp => ?_⟩
  have h1 : (fun r => g (c + (r * Real.cos p.2, r * Real.sin p.2))) =ᶠ[𝓝 p.1] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hp] with r hr using h r p.2 hr
  exact (radD_deriv hg c p.2 p.1).unique ((hasDerivAt_const p.1 (0:ℝ)).congr_of_eventuallyEq h1)

/-- ∫ ∇g(q)·(q-c)/|q-c|² dq = -2π g(c). -/
theorem polar_int (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (c : ℝ × ℝ) :
    ∫ q : ℝ × ℝ, ((q.1 - c.1) / ((q.1 - c.1) ^ 2 + (q.2 - c.2) ^ 2) * fderiv ℝ g q (1, 0) +
      (q.2 - c.2) / ((q.1 - c.1) ^ 2 + (q.2 - c.2) ^ 2) * fderiv ℝ g q (0, 1)) = -(2 * π * g c) := by
  set F : ℝ × ℝ → ℝ := fun q => (q.1 - c.1) / ((q.1 - c.1) ^ 2 + (q.2 - c.2) ^ 2) * fderiv ℝ g q (1, 0) +
      (q.2 - c.2) / ((q.1 - c.1) ^ 2 + (q.2 - c.2) ^ 2) * fderiv ℝ g q (0, 1) with hF
  have h1 : ∫ q, F q = ∫ q, F (c + q) := (integral_add_left_eq_self F c).symm
  have hs : MeasurableSet (Ioi (0:ℝ) ×ˢ Ioo (-π) π) := measurableSet_Ioi.prod measurableSet_Ioo
  have h2 : ∫ q, F (c + q) = ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, radD g c p := by
    rw [← integral_comp_polarCoord_symm]
    refine setIntegral_congr_fun hs fun p hp => ?_
    have hr : (p.1 : ℝ) ≠ 0 := (ne_of_gt hp.1)
    have e1 : polarCoord.symm p = (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := rfl
    have e2 := Real.sin_sq_add_cos_sq p.2
    have e3 : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by linear_combination p.1 ^ 2 * e2
    have e4 : ((Real.cos p.2, Real.sin p.2) : ℝ × ℝ) = Real.cos p.2 • ((1:ℝ), (0:ℝ)) + Real.sin p.2 • ((0:ℝ), (1:ℝ)) := by
      simp
    change p.1 • F (c + polarCoord.symm p) = radD g c p
    rw [e1]
    unfold radD
    rw [e4, map_add, map_smul, map_smul]
    simp only [hF, Prod.fst_add, Prod.snd_add, add_sub_cancel_left, smul_eq_mul, e3]
    field_simp
  obtain ⟨R₀, h0, hR⟩ := radD_supp hg hc c
  have hi : IntegrableOn (radD g c) (Ioi (0:ℝ) ×ˢ Ioo (-π) π) := by
    have h3 : IntegrableOn (radD g c) (Icc 0 R₀ ×ˢ Icc (-π) π) :=
      (radD_cont hg c).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine h3.of_forall_sdiff_eq_zero hs fun p hp => hR p ?_
    rw [abs_of_pos hp.1.1]
    by_contra h
    exact hp.2 ⟨⟨(mem_Ioi.1 hp.1.1).le, not_lt.1 h⟩, Ioo_subset_Icc_self hp.1.2⟩
  have h4 : ∀ φ : ℝ, ∫ r in Ioi (0:ℝ), radD g c (r, φ) = -g c := by
    intro φ
    obtain ⟨R₁, -, h5⟩ := rad_supp hc c
    have h6 : ContDiff ℝ 1 fun r : ℝ => g (c + (r * Real.cos φ, r * Real.sin φ)) := hg.comp (by fun_prop)
    have h7 : HasCompactSupport fun r : ℝ => g (c + (r * Real.cos φ, r * Real.sin φ)) :=
      HasCompactSupport.intro (isCompact_Icc (a := -R₁) (b := R₁)) fun r hr => h5 r φ (by
        by_contra h; exact hr (abs_le.1 (not_lt.1 h)))
    have h8 := h7.integral_Ioi_deriv_eq h6 0
    rw [show deriv (fun r : ℝ => g (c + (r * Real.cos φ, r * Real.sin φ))) = fun r => radD g c (r, φ) from
      funext fun r => (radD_deriv hg c φ r).deriv] at h8
    rw [h8, zero_mul, zero_mul, show ((0:ℝ), (0:ℝ)) = 0 from rfl, add_zero]
  rw [h1, h2]
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [IntegrableOn, ← Measure.prod_restrict] at hi
  rw [← Measure.prod_restrict, integral_prod_symm _ hi]
  simp only [h4]
  rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul]
  ring

end Source

section SourceLap
variable {g : ℝ × ℝ → ℝ}

/-- One source: ∫ (∂₁𝓛 ∂₁g + ∂₂𝓛 ∂₂g) = -2π g(w'), and zero for the source at infinity. -/
theorem src_lap (p : OnePoint ℂ) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    ∫ q, (dL₁ (wL q) p * fderiv ℝ g q (1, 0) + dL₂ (wL q) p * fderiv ℝ g q (0, 1)) =
      -(2 * π * p.elim 0 fun w => g (w.re, w.im)) := by
  induction p using OnePoint.rec with
  | infty => simp [dL₁, dL₂]
  | coe w' =>
    have h := polar_int hg hc (w'.re, w'.im)
    rw [OnePoint.elim_some, ← h]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    change dL₁ (wL (q.1, q.2)) w' * fderiv ℝ g q (1, 0) + dL₂ (wL (q.1, q.2)) w' * fderiv ℝ g q (0, 1) = _
    rw [dL₁_coord, dL₂_coord]

end SourceLap
end Grad

/-- **(5.2) at Δ = 1, weak derivatives.**  The integrals of the gradient kernels are the weak first derivatives of the
potential. -/
theorem weak_line (μ : Measure (OnePoint ℂ)) [IsFiniteMeasure μ] {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) :
    ∫ q : ℝ × ℝ, Axis.VL μ q.1 q.2 * fderiv ℝ g q (1, 0) = -∫ q : ℝ × ℝ, gL₁ μ q.1 q.2 * g q ∧
      ∫ q : ℝ × ℝ, Axis.VL μ q.1 q.2 * fderiv ℝ g q (0, 1) = -∫ q : ℝ × ℝ, gL₂ μ q.1 q.2 * g q :=
  ⟨Grad.weak_of_source Grad.unif_log Grad.unif_dL₁ (Grad.test_deriv (m := 0) hg (by norm_num) _).continuous
      (hc.fderiv_apply ℝ _) hg.continuous hc (fun p => Grad.src₁ p hg hc) μ,
    Grad.weak_of_source Grad.unif_log Grad.unif_dL₂ (Grad.test_deriv (m := 0) hg (by norm_num) _).continuous
      (hc.fderiv_apply ℝ _) hg.continuous hc (fun p => Grad.src₂ p hg hc) μ⟩

/-- **(5.2) at Δ = 1, the Laplacian.**  Δ V = 2πμ in the plane in the sense of distributions; the mass at infinity does not
contribute. -/
theorem lap_line (μ : Measure (OnePoint ℂ)) [IsFiniteMeasure μ] {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) :
    ∫ q : ℝ × ℝ, Axis.VL μ q.1 q.2 * lap g q = 2 * π * ∫ p : OnePoint ℂ, p.elim 0 (fun w => g (w.re, w.im)) ∂μ :=
  (Grad.lap_of_source Grad.unif_log Grad.unif_dL₁ Grad.unif_dL₂ (fun p _ h1 h2 => Grad.src₁ p h1 h2)
    (fun p _ h1 h2 => Grad.src₂ p h1 h2) hg hc (fun p => Grad.src_lap p (hg.of_le (by norm_num)) hc) μ).2

#print axioms weak_line
#print axioms lap_line

end XXZ.AnnalsGibbs.TBA.Lim
