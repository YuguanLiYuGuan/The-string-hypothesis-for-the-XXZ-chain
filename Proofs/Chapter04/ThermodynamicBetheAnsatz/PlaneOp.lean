import AnnalsGibbs.ClaudeTBAPlaneKernel
import AnnalsGibbs.ClaudeTBASpace

/-!
The kernels of Section 4.4 as finite measures.  With C_c(k) = cosh(π c k):
s_c has transform 1/(2 C_c), κ_{y,x} has transform C_y/C_x, and the diagonal kernel
𝒟_{c,d} = s_{min} * κ_{|c-d|,max} has transform C_{c-d}/(2 C_c C_d).
The identities used by the elimination follow from the addition theorem of cosh.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Plane

/-! ### Measures with a continuous density -/

/-- A bounded continuous integrable nonnegative density. -/
structure Den (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  int : Integrable f
  nonneg : ∀ x, 0 ≤ f x
  bdd : ∃ C, ∀ x, f x ≤ C

/-- The measure f dx. -/
def dens (f : ℝ → ℝ) : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (f x)

section Dens
variable {f g : ℝ → ℝ}

theorem Den.meas (hf : Den f) : Measurable fun x => ENNReal.ofReal (f x) :=
  hf.cont.measurable.ennreal_ofReal

theorem Den.finite (hf : Den f) : IsFiniteMeasure (dens f) :=
  isFiniteMeasure_withDensity_ofReal hf.int.2

/-- The density as a bounded continuous function. -/
def Den.toB (hf : Den f) : ℝ →ᵇ ℝ := ofNormedAddCommGroup f hf.cont hf.bdd.choose fun x => by
  rw [Real.norm_of_nonneg (hf.nonneg x)]; exact hf.bdd.choose_spec x

/-- The density as an element of L¹ ∩ C_b. -/
def Den.toE (hf : Den f) : BInt := BInt.mk hf.toB hf.int

theorem Den.toE_fn (hf : Den f) (x : ℝ) : hf.toE.fn x = f x := rfl

theorem integral_dens {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hf : Den f)
    (φ : ℝ → E) : ∫ y, φ y ∂dens f = ∫ y, f y • φ y := by
  rw [dens, integral_withDensity_eq_integral_toReal_smul hf.meas
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun y => by
    simp only [ENNReal.toReal_ofReal (hf.nonneg y)])

theorem lintegral_dens (hf : Den f) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ y, φ y ∂dens f = ∫⁻ y, ENNReal.ofReal (f y) * φ y :=
  lintegral_withDensity_eq_lintegral_mul _ hf.meas hφ

theorem dens_real (hf : Den f) : (dens f).real univ = ∫ x, f x := by
  haveI := hf.finite
  have h := integral_dens hf fun _ => (1:ℝ)
  simpa using h

theorem charFun_dens (hf : Den f) (k : ℝ) :
    charFun (dens f) k = ∫ w : ℝ, Complex.exp (k * w * Complex.I) * f w := by
  rw [charFun_apply_real, integral_dens hf]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  change ((f w : ℝ) : ℂ) * _ = _
  ring

/-- Convolution with a density. -/
theorem mcv_dens (hf : Den f) (φ : ℝ → ℝ) (x : ℝ) : mcv (dens f) φ x = ∫ y, f (x - y) * φ y := by
  unfold mcv
  rw [integral_dens hf]
  have h := integral_sub_left_eq_self (fun y => f y • φ (x - y)) volume x
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [sub_sub_cancel]

theorem dens_add (hf : Den f) (hg : Den g) : dens (fun x => f x + g x) = dens f + dens g := by
  unfold dens
  rw [← withDensity_add_left hf.meas]
  congr 1
  funext x
  exact ENNReal.ofReal_add (hf.nonneg x) (hg.nonneg x)

theorem Den.add (hf : Den f) (hg : Den g) : Den fun x => f x + g x where
  cont := hf.cont.add hg.cont
  int := hf.int.add hg.int
  nonneg x := add_nonneg (hf.nonneg x) (hg.nonneg x)
  bdd := by
    obtain ⟨C, hC⟩ := hf.bdd
    obtain ⟨D, hD⟩ := hg.bdd
    exact ⟨C + D, fun x => add_le_add (hC x) (hD x)⟩

theorem Den.mcv (hf : Den f) (ν : Measure ℝ) [IsFiniteMeasure ν] : Den (mcv ν f) where
  cont := continuous_mcv ν hf.toB
  int := integrable_mcv ν hf.cont hf.int
  nonneg x := integral_nonneg fun y => hf.nonneg _
  bdd := ⟨_, fun x => (le_abs_self _).trans (norm_mcv_le ν hf.toB x)⟩

/-- Convolution of a finite measure with a density. -/
theorem conv_dens (hf : Den f) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ν ∗ dens f = dens (Plane.mcv ν f) := by
  haveI := hf.finite
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  rw [Measure.lintegral_conv hφ, lintegral_dens (hf.mcv ν) hφ]
  have h1 : ∀ x, ∫⁻ y, φ (x + y) ∂dens f = ∫⁻ y, ENNReal.ofReal (f (y - x)) * φ y := by
    intro x
    have h3 : Measurable fun y => φ (x + y) := hφ.comp (measurable_const_add x)
    rw [lintegral_dens hf h3]
    have h2 := lintegral_add_left_eq_self (μ := volume)
      (fun y => ENNReal.ofReal (f (y - x)) * φ y) x
    rw [← h2]
    refine lintegral_congr fun y => ?_
    rw [add_sub_cancel_left]
  simp_rw [h1]
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (f (p.2 - p.1)) * φ p.2 :=
    ((hf.cont.comp (by fun_prop)).measurable.ennreal_ofReal).mul (hφ.comp measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun y => ?_
  have hi : Integrable (fun x => f (y - x)) ν := integrable_shift ν hf.toB y
  have hm' : Measurable fun x => ENNReal.ofReal (f (y - x)) :=
    (hf.cont.comp (by fun_prop : Continuous fun x : ℝ => y - x)).measurable.ennreal_ofReal
  rw [lintegral_mul_const _ hm',
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => hf.nonneg _)]
  rfl

theorem dens_inj (hf : Den f) (hg : Den g) (h : dens f = dens g) : f = g := by
  have h1 : (fun x => ENNReal.ofReal (f x)) =ᵐ[volume] fun x => ENNReal.ofReal (g x) :=
    (withDensity_eq_iff hf.meas.aemeasurable hg.meas.aemeasurable
      (by
        haveI := hf.finite
        have := measure_ne_top (dens f) univ
        rwa [dens, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this)).1 h
  have h2 : f =ᵐ[volume] g := by
    filter_upwards [h1] with x hx
    exact (ENNReal.ofReal_eq_ofReal_iff (hf.nonneg x) (hg.nonneg x)).1 hx
  exact (hf.cont.ae_eq_iff_eq volume hg.cont).1 h2

end Dens

/-! ### The kernels -/

/-- C_c(k) = cosh(π c k). -/
def Ch (c k : ℝ) : ℝ := Real.cosh (π * c * k)

theorem Ch_pos (c k : ℝ) : 0 < Ch c k := Real.cosh_pos _

theorem Ch_zero (k : ℝ) : Ch 0 k = 1 := by simp [Ch]

theorem Ch_abs (c k : ℝ) : Ch |c| k = Ch c k := by
  unfold Ch
  rcases abs_choice c with h | h <;> rw [h]
  rw [mul_neg, neg_mul, Real.cosh_neg]

/-- 2 C_c C_d = C_{c+d} + C_{c-d}. -/
theorem two_Ch (c d k : ℝ) : 2 * Ch c k * Ch d k = Ch (c+d) k + Ch (c-d) k := by
  unfold Ch
  rw [show π * (c+d) * k = π * c * k + π * d * k by ring,
    show π * (c-d) * k = π * c * k - π * d * k by ring, Real.cosh_add, Real.cosh_sub]
  ring

theorem den_sP {c : ℝ} (hc : 0 < c) : Den (sP c) where
  cont := continuous_sP hc
  int := integrable_sP hc
  nonneg x := (sP_pos hc x).le
  bdd := ⟨1 / (4 * π * c), fun x => by
    unfold sP
    refine mul_le_of_le_one_right (by positivity) ?_
    exact inv_le_one_of_one_le₀ (Real.one_le_cosh _)⟩

theorem den_kap {y x : ℝ} (hy : 0 ≤ y) (hx : y < x) : Den (kap y x) where
  cont := continuous_kap hy hx
  int := integrable_kap hy hx
  nonneg w := (kap_pos hy hx w).le
  bdd := ⟨_, kap_le hy hx⟩

open Classical in
/-- The measure s_c dx, for c > 0. -/
def sM (c : ℝ) : Measure ℝ := if 0 < c then dens (sP c) else 0

open Classical in
/-- The measure κ_{y,x} dw, for 0 ≤ y < x. -/
def kM (y x : ℝ) : Measure ℝ := if 0 ≤ y ∧ y < x then dens (kap y x) else 0

theorem sM_of {c : ℝ} (hc : 0 < c) : sM c = dens (sP c) := ite_eq_left hc

theorem kM_of {y x : ℝ} (hy : 0 ≤ y) (hx : y < x) : kM y x = dens (kap y x) := ite_eq_left ⟨hy, hx⟩

instance (c : ℝ) : IsFiniteMeasure (sM c) := by
  unfold sM
  split_ifs with h
  · exact (den_sP h).finite
  · infer_instance

instance (y x : ℝ) : IsFiniteMeasure (kM y x) := by
  unfold kM
  split_ifs with h
  · exact (den_kap h.1 h.2).finite
  · infer_instance

theorem charFun_sM {c : ℝ} (hc : 0 < c) (k : ℝ) :
    charFun (sM c) k = ((1 / (2 * Ch c k) : ℝ) : ℂ) := by
  rw [sM_of hc, charFun_dens (den_sP hc), sP_eq hc, fourier_sLine (by positivity)]
  unfold Ch
  push_cast
  rfl

theorem charFun_kM {y x : ℝ} (hy : 0 ≤ y) (hx : y < x) (k : ℝ) :
    charFun (kM y x) k = ((Ch y k / Ch x k : ℝ) : ℂ) := by
  rw [kM_of hy hx, charFun_dens (den_kap hy hx), fourier_kap hy hx]
  rfl

theorem integral_sP {c : ℝ} (hc : 0 < c) : ∫ x, sP c x = 1 / 2 := by
  rw [sP_eq hc, integral_sLine (by positivity)]

theorem integral_kap {y x : ℝ} (hy : 0 ≤ y) (hx : y < x) : ∫ w, kap y x w = 1 := by
  have h := fourier_kap hy hx 0
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, mul_zero, Real.cosh_zero,
    div_one, Complex.ofReal_one] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

theorem sM_mass (c : ℝ) : (sM c).real univ ≤ 1 / 2 := by
  unfold sM
  split_ifs with h
  · rw [dens_real (den_sP h), integral_sP h]
  · simp

theorem kM_mass (y x : ℝ) : (kM y x).real univ ≤ 1 := by
  unfold kM
  split_ifs with h
  · rw [dens_real (den_kap h.1 h.2), integral_kap h.1 h.2]
  · simp

/-- The diagonal kernel 𝒟_{c,d} as a measure. -/
def dM (c d : ℝ) : Measure ℝ := sM (min c d) ∗ kM |c - d| (max c d)

instance (c d : ℝ) : IsFiniteMeasure (dM c d) := by unfold dM; infer_instance

theorem max_parts {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    0 < min c d ∧ 0 ≤ |c - d| ∧ |c - d| < max c d := by
  refine ⟨lt_min hc hd, abs_nonneg _, abs_lt.2 ⟨?_, ?_⟩⟩
  · linarith [le_max_right c d]
  · linarith [le_max_left c d]

theorem Ch_min_max (c d k : ℝ) : Ch (min c d) k * Ch (max c d) k = Ch c k * Ch d k := by
  rcases le_total c d with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, mul_comm]

/-- The transform of 𝒟_{c,d} is C_{c-d}/(2 C_c C_d). -/
theorem charFun_dM {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (k : ℝ) :
    charFun (dM c d) k = ((Ch (c-d) k / (2 * Ch c k * Ch d k) : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := max_parts hc hd
  rw [dM, charFun_conv, charFun_sM h1, charFun_kM h2 h3, ← Complex.ofReal_mul, Ch_abs]
  congr 1
  have h4 := Ch_min_max c d k
  have := Ch_pos (min c d) k
  have := Ch_pos (max c d) k
  rw [mul_assoc 2, ← h4]
  field_simp

/-- The density of 𝒟_{c,d}. -/
def dP (c d x : ℝ) : ℝ := ∫ y, sP (min c d) (x - y) * kap |c - d| (max c d) y

theorem dP_eq {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    dP c d = mcv (kM |c - d| (max c d)) (sP (min c d)) := by
  obtain ⟨h1, h2, h3⟩ := max_parts hc hd
  funext x
  rw [kM_of h2 h3]
  unfold mcv
  rw [integral_dens (den_kap h2 h3)]
  unfold dP
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [mul_comm]

theorem den_dP {c d : ℝ} (hc : 0 < c) (hd : 0 < d) : Den (dP c d) := by
  rw [dP_eq hc hd]; exact (den_sP (max_parts hc hd).1).mcv _

theorem dM_eq {c d : ℝ} (hc : 0 < c) (hd : 0 < d) : dM c d = dens (dP c d) := by
  rw [dP_eq hc hd, ← conv_dens (den_sP (max_parts hc hd).1), ← sM_of (max_parts hc hd).1, dM,
    Measure.conv_comm]

/-- 𝒟_{c,d} is the continuous integrable function with transform C_{c-d}/(2 C_c C_d). -/
theorem fourier_dP {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (k : ℝ) :
    ∫ w : ℝ, Complex.exp (k * w * Complex.I) * dP c d w =
      ((Ch (c-d) k / (2 * Ch c k * Ch d k) : ℝ) : ℂ) := by
  rw [← charFun_dens (den_dP hc hd), ← dM_eq hc hd, charFun_dM hc hd]

theorem dP_pos {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (x : ℝ) : 0 < dP c d x := by
  obtain ⟨h1, h2, h3⟩ := max_parts hc hd
  have hpos : ∀ y, 0 < sP (min c d) (x - y) * kap |c - d| (max c d) y := fun y =>
    mul_pos (sP_pos h1 _) (kap_pos h2 h3 _)
  have hi : Integrable fun y => sP (min c d) (x - y) * kap |c - d| (max c d) y :=
    (den_kap h2 h3).int.bdd_mul (c := 1 / (4 * π * min c d))
      ((continuous_sP h1).comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (sP_pos h1 _).le]
        unfold sP
        exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (Real.one_le_cosh _)))
  unfold dP
  rw [integral_pos_iff_support_of_nonneg (fun y => (hpos y).le) hi]
  have : Function.support (fun y => sP (min c d) (x - y) * kap |c - d| (max c d) y) = univ :=
    eq_univ_of_forall fun y => (hpos y).ne'
  rw [this]; simp

theorem integral_dP {c d : ℝ} (hc : 0 < c) (hd : 0 < d) : ∫ x, dP c d x = 1 / 2 := by
  have h := fourier_dP hc hd 0
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at h
  rw [integral_complex_ofReal] at h
  have h1 : ∫ x, dP c d x = Ch (c-d) 0 / (2 * Ch c 0 * Ch d 0) := by exact_mod_cast h
  rw [h1]; simp [Ch]

theorem dM_mass (c d : ℝ) (hc : 0 < c) (hd : 0 < d) : (dM c d).real univ = 1 / 2 := by
  rw [dM_eq hc hd, dens_real (den_dP hc hd), integral_dP hc hd]

/-- C_d/C_{c+d} = 1/(2 C_c) + 𝒟_{c,d} C_d/C_{c+d}. -/
theorem kM_step {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    kM d (c+d) = sM c + dM c d ∗ kM d (c+d) := by
  refine Measure.ext_of_charFun (funext fun k => ?_)
  have h1 : charFun (sM c + dM c d ∗ kM d (c+d)) k =
      charFun (sM c) k + charFun (dM c d ∗ kM d (c+d)) k := by
    rw [charFun_apply_real, charFun_apply_real, charFun_apply_real]
    have hb : ∀ ν : Measure ℝ, IsFiniteMeasure ν →
        Integrable (fun x : ℝ => Complex.exp (k * x * Complex.I)) ν := fun ν _ => by
      refine (integrable_const (1:ℝ)).mono (by fun_prop) (Eventually.of_forall fun x => ?_)
      have : (k * x * Complex.I : ℂ) = ((k * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]; simp
    exact integral_add_measure (hb _ inferInstance) (hb _ inferInstance)
  rw [h1, charFun_conv, charFun_sM hc, charFun_dM hc hd, charFun_kM hd.le (by linarith),
    ← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 1
  have h2 := two_Ch c d k
  have := Ch_pos c k
  have := Ch_pos d k
  have := Ch_pos (c+d) k
  field_simp
  linear_combination h2

/-- C_0/C_c = 2 · 1/(2 C_c). -/
theorem kap_zero {c : ℝ} (hc : 0 < c) (w : ℝ) : kap 0 c w = sP c w + sP c w := by
  unfold kap sP
  have h := Real.cosh_pos (w / (2*c))
  have h2 := Real.cosh_sq (w / (2*c))
  rw [mul_zero, zero_div, Real.cos_zero, one_pow, ← h2]
  field_simp
  ring

theorem kM_zero {c : ℝ} (hc : 0 < c) : kM 0 c = sM c + sM c := by
  rw [kM_of le_rfl hc, sM_of hc, ← dens_add (den_sP hc) (den_sP hc)]
  exact congrArg dens (funext (kap_zero hc))

/-- The same identity for the densities: κ = s_c + 𝒟_{c,d} * κ. -/
theorem kap_step {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (x : ℝ) :
    kap d (c+d) x = sP c x + mcv (dM c d) (kap d (c+d)) x := by
  have hk := den_kap hd.le (by linarith : d < c + d)
  have h := kM_step hc hd
  rw [kM_of hd.le (by linarith), sM_of hc, conv_dens hk, ← dens_add (den_sP hc) (hk.mcv _)] at h
  exact congrFun (dens_inj hk ((den_sP hc).add (hk.mcv _)) h) x

#print axioms kM_step
#print axioms fourier_dP
#print axioms kap_step
end XXZ.AnnalsGibbs.TBA.Plane
end
