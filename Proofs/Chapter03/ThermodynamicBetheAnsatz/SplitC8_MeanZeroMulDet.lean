import AnnalsGibbs.ClaudeTBASplitC

/-!
The two estimates of Section 3.2 in the form of the text, and (3.14) in absolute mean (04_inversion.tex:161-168, 313-346).

Proposition 3.2 states p_D = 1 + O(e^{-γL}) uniformly on compact sets with probability tending to one, and that the matrix of p_D
is bounded in operator norm, so that |p_D| ≤ C.  The estimate before (3.14) bounds E_L|p_D((B'/B - A'/A)/(2rL) - d_D(·;b,z_L))|
by CL^{-1/4}√(log L), with d_D at the field z_L → z of the sector.

- `EstP.of_rate`: the first statement of Proposition 3.2 gives (P1).  `EstP.estM`: with |p_D| ≤ C it gives E_L|p_D - 1| → 0,
  uniformly on compact sets (`EstM`), and `EstM.estP` is the converse direction, by the submean inequality.
- `EstDer.of_fields`, `SecEst.of_text`: together with d_D(·;b,z_L) → d_D(·;b,z), which follows from the joint continuity of d_D in
  the field and the spectral parameter, the second estimate gives (P2) with d_D at (b,z).
- `MeanZero.deriv`: Cauchy's estimate in absolute mean, so that p_D' → 0 in absolute mean locally uniformly.
- `eq_314_mean`: multiplied by p_D, the left sides of (3.14) converge in absolute mean, uniformly on compact subsets of the strip
  without the excluded lines.  Here p_DB'/B means AB'/(h_0h_D), also at the zeros of B.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Inv
open Lim Seg InnerProductSpace Smooth Har

/-! ### Convergence in absolute mean -/

section Mean
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)} {U : Set ℂ} {f g : ∀ L, Ω L → ℂ → ℂ}

theorem MeanZero.congr (hf : MeanZero P U f) (h : ∀ᶠ L in atTop, ∀ ω, ∀ ζ ∈ U, f L ω ζ = g L ω ζ) : MeanZero P U g :=
  fun K hK hKU => (hf K hK hKU).congr' (h.mono fun L hL => iSup_congr fun ζ => iSup_congr fun hζ =>
    lintegral_congr fun ω => by rw [hL ω ζ (hKU hζ)])

theorem MeanZero.neg (hf : MeanZero P U f) : MeanZero P U fun L ω ζ => -f L ω ζ := fun K hK hKU => by
  simpa only [eNorm_neg] using hf K hK hKU

variable [∀ L, DiscreteMeasurableSpace (Ω L)]

theorem MeanZero.add (hf : MeanZero P U f) (hg : MeanZero P U g) : MeanZero P U fun L ω ζ => f L ω ζ + g L ω ζ :=
  fun K hK hKU => by
  have h1 := (hf K hK hKU).add (hg K hK hKU)
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun L => zero_le) fun L => ?_
  refine iSup₂_le fun ζ hζ => ?_
  calc ∫⁻ ω, ‖f L ω ζ + g L ω ζ‖ₑ ∂P L ≤ ∫⁻ ω, (‖f L ω ζ‖ₑ + ‖g L ω ζ‖ₑ) ∂P L := lintegral_mono fun ω => eNorm_add_le _ _
    _ = ∫⁻ ω, ‖f L ω ζ‖ₑ ∂P L + ∫⁻ ω, ‖g L ω ζ‖ₑ ∂P L := lintegral_add_left Measurable.of_discrete _
    _ ≤ _ := add_le_add (le_iSup₂ (f := fun ζ (_ : ζ ∈ K) => ∫⁻ ω, ‖f L ω ζ‖ₑ ∂P L) ζ hζ)
      (le_iSup₂ (f := fun ζ (_ : ζ ∈ K) => ∫⁻ ω, ‖g L ω ζ‖ₑ ∂P L) ζ hζ)

/-- Multiplication by functions that do not depend on the sample and are bounded on compact sets, for large L. -/
theorem MeanZero.mul_det {φ : ℕ → ℂ → ℂ} (hf : MeanZero P U f)
    (hφ : ∀ K : Set ℂ, IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ᶠ L in atTop, ∀ ζ ∈ K, ‖φ L ζ‖ ≤ C) :
    MeanZero P U fun L ω ζ => f L ω ζ * φ L ζ := fun K hK hKU => by
  obtain ⟨C, hC⟩ := hφ K hK hKU
  have h1 := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal C) (hf K hK hKU) (.inr ENNReal.ofReal_ne_top)
  rw [zero_mul] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun L => zero_le)
    (hC.mono fun L hL => iSup₂_le fun ζ hζ => ?_)
  calc ∫⁻ ω, ‖f L ω ζ * φ L ζ‖ₑ ∂P L ≤ ∫⁻ ω, ‖f L ω ζ‖ₑ * ENNReal.ofReal C ∂P L := lintegral_mono fun ω => by
        rw [eNorm_mul, ← ofReal_norm (φ L ζ)]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hL ζ hζ)) _
    _ = (∫⁻ ω, ‖f L ω ζ‖ₑ ∂P L) * ENNReal.ofReal C := lintegral_mul_const _ Measurable.of_discrete
    _ ≤ _ := mul_le_mul_left (le_iSup₂ (f := fun ζ (_ : ζ ∈ K) => ∫⁻ ω, ‖f L ω ζ‖ₑ ∂P L) ζ hζ) _

/-- Functions that do not depend on the sample and tend to zero uniformly on compact sets. -/
theorem MeanZero.of_det [∀ L, IsProbabilityMeasure (P L)] {φ : ℕ → ℂ → ℂ}
    (hφ : ∀ K : Set ℂ, IsCompact K → K ⊆ U → ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ ζ ∈ K, ‖φ L ζ‖ ≤ ε) :
    MeanZero P U fun L _ ζ => φ L ζ := fun K hK hKU => by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨δ, h0, h1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  filter_upwards [hφ K hK hKU δ (by exact_mod_cast h0)] with L hL
  refine iSup₂_le fun ζ hζ => ?_
  rw [lintegral_const, measure_univ, mul_one, ← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal (hL ζ hζ)).trans (by rw [ENNReal.ofReal_coe_nnreal]; exact h1.le)

/-- **Cauchy's estimate in absolute mean**: if E_L|g| → 0 uniformly on compact subsets of U, then so does E_L|g'|. -/
theorem MeanZero.deriv [∀ L, IsProbabilityMeasure (P L)] (hU : IsOpen U) (hg : ∀ L ω, DifferentiableOn ℂ (g L ω) U)
    (h : MeanZero P U g) : MeanZero P U fun L ω ζ => deriv (g L ω) ζ := fun K hK hKU => by
  obtain ⟨ρ, hρ, hρU⟩ := hK.exists_cthickening_subset_open hU hKU
  have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ρ⁻¹) (h _ hK.cthickening hρU) (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun L => zero_le) fun L => ?_
  refine iSup₂_le fun ζ hζ => ?_
  have hB : closedBall ζ ρ ⊆ cthickening ρ K := closedBall_subset_cthickening hζ ρ
  have hS : ∀ θ : ℝ, circleMap ζ ρ θ ∈ cthickening ρ K := fun θ => hB (circleMap_mem_closedBall ζ hρ.le θ)
  set M := ⨆ w ∈ cthickening ρ K, ∫⁻ ω, ‖g L ω w‖ₑ ∂P L with hM
  set a := ENNReal.ofReal ((2*π)⁻¹ * ρ⁻¹) with ha
  -- the bound by the mean over the circle
  have h2 : ∀ ω, ‖_root_.deriv (g L ω) ζ‖ₑ ≤ a * ∫⁻ θ in Ioc (0:ℝ) (2*π), ‖g L ω (circleMap ζ ρ θ)‖ₑ := fun ω => by
    have d1 : DiffContOnCl ℂ (g L ω) (ball ζ ρ) := ((hg L ω).mono (hB.trans hρU)).diffContOnCl_ball subset_rfl
    have d2 : _root_.deriv (g L ω) ζ = (2 * π * Complex.I)⁻¹ • ∮ z in C(ζ, ρ), (1 / (z - ζ) ^ 2) • g L ω z := by
      rw [d1.deriv_eq_smul_circleIntegral hρ, inv_smul_smul₀ Complex.two_pi_I_ne_zero]
    rw [d2, circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_smul]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun θ => le_of_eq ?_
    beta_reduce
    rw [smul_smul, smul_smul, smul_eq_mul, eNorm_mul]
    congr 1
    rw [← ofReal_norm]
    refine congrArg ENNReal.ofReal ?_
    rw [deriv_circleMap, circleMap_sub_center, norm_mul, norm_mul, norm_mul, norm_div, norm_one, norm_pow, norm_circleMap_zero,
      Complex.norm_I, norm_inv, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      abs_of_pos hρ, Complex.norm_ofNat]
    field_simp
  -- Tonelli
  have m1 : Measurable (Function.uncurry fun (θ : ℝ) (ω : Ω L) => ‖g L ω (circleMap ζ ρ θ)‖ₑ) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => (((hg L ω).continuousOn.mono hρU).comp_continuous
      (continuous_circleMap ζ ρ) hS).eNorm) fun _ => Measurable.of_discrete
  calc ∫⁻ ω, ‖_root_.deriv (g L ω) ζ‖ₑ ∂P L
      ≤ ∫⁻ ω, (a * ∫⁻ θ in Ioc (0:ℝ) (2*π), ‖g L ω (circleMap ζ ρ θ)‖ₑ) ∂P L := lintegral_mono h2
    _ = a * ∫⁻ θ in Ioc (0:ℝ) (2*π), (∫⁻ ω, ‖g L ω (circleMap ζ ρ θ)‖ₑ ∂P L) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_lintegral_swap (f := fun (ω : Ω L) (θ : ℝ) => ‖g L ω (circleMap ζ ρ θ)‖ₑ)
            (m1.comp measurable_swap).aemeasurable]
    _ ≤ a * ∫⁻ _ in Ioc (0:ℝ) (2*π), M := by
        refine mul_le_mul_right (lintegral_mono fun θ => ?_) _
        exact le_iSup₂ (f := fun w (_ : w ∈ cthickening ρ K) => ∫⁻ ω, ‖g L ω w‖ₑ ∂P L) _ (hS θ)
    _ = ENNReal.ofReal ρ⁻¹ * M := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_left_comm, mul_comm, ha, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        field_simp
end Mean

/-! ### (3.14) in absolute mean -/

section Core
variable {U : Set ℂ} {c G d : ℂ → ℂ}

/-- p' = (A'B + AB')/H - pH'/H for H = cG^n, also at the zeros of A and B. -/
theorem quot_deriv_all (hU : IsOpen U) (hc : DifferentiableOn ℂ c U) (hc0 : ∀ ζ ∈ U, c ζ ≠ 0) (hG : DifferentiableOn ℂ G U)
    (hG0 : ∀ ζ ∈ U, G ζ ≠ 0) (n : ℕ) {A B : ℂ → ℂ} (hA : DifferentiableOn ℂ A U) (hB : DifferentiableOn ℂ B U)
    {ζ : ℂ} (hζ : ζ ∈ U) : deriv (quot (fun ζ => c ζ * G ζ ^ n) A B) ζ =
      (deriv A ζ * B ζ + A ζ * deriv B ζ) / (c ζ * G ζ ^ n) -
        quot (fun ζ => c ζ * G ζ ^ n) A B ζ * (logDeriv c ζ + n * logDeriv G ζ) := by
  have hn := hU.mem_nhds hζ
  have dA := (hA.differentiableAt hn).hasDerivAt
  have dB := (hB.differentiableAt hn).hasDerivAt
  have dc := (hc.differentiableAt hn).hasDerivAt
  have dG := (hG.differentiableAt hn).hasDerivAt
  have c0 := hc0 ζ hζ
  have G0 := hG0 ζ hζ
  have h1 := (dA.mul dB).div (dc.mul (dG.pow n)) (mul_ne_zero c0 (pow_ne_zero n G0))
  have h2 : HasDerivAt (quot (fun ζ => c ζ * G ζ ^ n) A B) _ ζ := h1
  rw [h2.deriv]
  simp only [logDeriv_apply, quot, Pi.mul_apply, Pi.pow_apply]
  rcases Nat.eq_zero_or_pos n with rfl | h3
  · field_simp
    simp
    ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    field_simp
    ring

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)}
  [∀ L, IsProbabilityMeasure (P L)] {n : ℕ → ℕ} {A B : ∀ L, Ω L → ℂ → ℂ}

/-- **(3.14) in absolute mean** (04_inversion.tex:337-346).  Let H = cG^{n(L)}, n(L) → ∞, p = AB/H, and let E_L|p - 1| → 0 and
E_L|p((B'/B - A'/A)/(2n) - d)| → 0 uniformly on compact subsets of U.  Then pB'/(nB) → G'/(2G) + d and pA'/(nA) → G'/(2G) - d in
absolute mean, uniformly on compact subsets of U, where pB'/B = AB'/H and pA'/A = A'B/H. -/
theorem split_mean (hU : IsOpen U) (hc : DifferentiableOn ℂ c U) (hc0 : ∀ ζ ∈ U, c ζ ≠ 0) (hG : DifferentiableOn ℂ G U)
    (hG0 : ∀ ζ ∈ U, G ζ ≠ 0) (hd : ContinuousOn d U) (hn : Tendsto n atTop atTop)
    (hA : ∀ L ω, DifferentiableOn ℂ (A L ω) U) (hB : ∀ L ω, DifferentiableOn ℂ (B L ω) U)
    (h1 : MeanZero P U fun L ω ζ => quot (fun ζ => c ζ * G ζ ^ n L) (A L ω) (B L ω) ζ - 1)
    (h2 : MeanZero P U fun L ω ζ => wron (fun ζ => c ζ * G ζ ^ n L) (A L ω) (B L ω) ζ / (2 * (n L : ℂ)) -
      quot (fun ζ => c ζ * G ζ ^ n L) (A L ω) (B L ω) ζ * d ζ) :
    (MeanZero P U fun L ω ζ => A L ω ζ * deriv (B L ω) ζ / (c ζ * G ζ ^ n L) / n L - (logDeriv G ζ / 2 + d ζ)) ∧
    MeanZero P U fun L ω ζ => deriv (A L ω) ζ * B L ω ζ / (c ζ * G ζ ^ n L) / n L - (logDeriv G ζ / 2 - d ζ) := by
  have hH : ∀ L, ∀ ζ ∈ U, c ζ * G ζ ^ n L ≠ 0 := fun L ζ hζ => mul_ne_zero (hc0 ζ hζ) (pow_ne_zero _ (hG0 ζ hζ))
  have hq : ∀ L ω, DifferentiableOn ℂ (fun ζ => quot (fun ζ => c ζ * G ζ ^ n L) (A L ω) (B L ω) ζ - 1) U := fun L ω =>
    (((hA L ω).mul (hB L ω)).div (hc.mul (hG.pow (n L))) (hH L)).sub_const 1
  have h3 := h1.deriv hU hq
  have cc : ContinuousOn (logDeriv c) U := ((hc.deriv hU).continuousOn).div hc.continuousOn hc0
  have cG : ContinuousOn (logDeriv G) U := ((hG.deriv hU).continuousOn).div hG.continuousOn hG0
  have n1 : ∀ m : ℕ, ∀ᶠ L in atTop, m ≤ n L := fun m => hn.eventually_ge_atTop m
  have b0 : ∀ {L : ℕ}, 1 ≤ n L → ‖(2 * (n L : ℂ))⁻¹‖ ≤ 1 := fun {L} hL => by
    have : (1:ℝ) ≤ n L := by exact_mod_cast hL
    rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by linarith)
  -- the three deterministic factors
  have k1 := h3.mul_det (φ := fun L _ => (2 * (n L : ℂ))⁻¹) fun K _ _ => ⟨1, (n1 1).mono fun L hL ζ _ => b0 hL⟩
  have k2 : ∀ σ : ℂ, ‖σ‖ ≤ 1 → MeanZero P U fun L ω ζ => (quot (fun ζ => c ζ * G ζ ^ n L) (A L ω) (B L ω) ζ - 1) *
      (logDeriv c ζ * (2 * (n L : ℂ))⁻¹ + logDeriv G ζ / 2 + σ * d ζ) := fun σ hσ => h1.mul_det fun K hK hKU => by
    obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn (cc.mono hKU)
    obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn ((cG.div_const 2).mono hKU)
    obtain ⟨C₃, hC₃⟩ := hK.exists_bound_of_continuousOn (hd.mono hKU)
    refine ⟨C₁ + C₂ + C₃, (n1 1).mono fun L hL ζ hζ => (norm_add₃_le).trans (add_le_add_three ?_ (hC₂ ζ hζ) ?_)⟩
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (b0 hL)).trans (hC₁ ζ hζ)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hσ).trans (hC₃ ζ hζ)
  have k3 : MeanZero P U fun L (_ : Ω L) ζ => logDeriv c ζ * (2 * (n L : ℂ))⁻¹ := MeanZero.of_det fun K hK hKU ε hε => by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (cc.mono hKU)
    obtain ⟨m, hm⟩ := exists_nat_gt (C / ε)
    filter_upwards [n1 (max 1 m)] with L hL ζ hζ
    have a1 : (1:ℝ) ≤ n L := by exact_mod_cast (le_max_left 1 m).trans hL
    have a2 : (m:ℝ) ≤ n L := by exact_mod_cast (le_max_right 1 m).trans hL
    have a3 : C ≤ ε * n L := by
      have := (div_lt_iff₀ hε).1 (hm.trans_le a2)
      linarith
    rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_natCast, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    nlinarith [hC ζ hζ]
  have key : ∀ᶠ L in atTop, ∀ ω, ∀ ζ ∈ U, deriv (fun ζ => quot (fun ζ => c ζ * G ζ ^ n L) (A L ω) (B L ω) ζ - 1) ζ =
      (deriv (A L ω) ζ * B L ω ζ + A L ω ζ * deriv (B L ω) ζ) / (c ζ * G ζ ^ n L) -
        quot (fun ζ => c ζ * G ζ ^ n L) (A L ω) (B L ω) ζ * (logDeriv c ζ + n L * logDeriv G ζ) :=
    Eventually.of_forall fun L ω ζ hζ => by rw [deriv_sub_const]; exact quot_deriv_all hU hc hc0 hG hG0 _ (hA L ω) (hB L ω) hζ
  constructor
  · refine (((k1.add (k2 1 (by simp))).add k3).add h2).congr ?_
    filter_upwards [n1 1, key] with L hL hk ω ζ hζ
    have hn0 : (n L : ℂ) ≠ 0 := by exact_mod_cast (by omega : n L ≠ 0)
    have c0 := hc0 ζ hζ
    have G0 := pow_ne_zero (n L) (hG0 ζ hζ)
    rw [hk ω ζ hζ]
    unfold wron quot
    beta_reduce
    generalize logDeriv c ζ = x
    generalize logDeriv G ζ = y
    generalize G ζ ^ n L = g at G0 ⊢
    field_simp
    ring
  · refine (((k1.add (k2 (-1) (by simp))).add k3).add h2.neg).congr ?_
    filter_upwards [n1 1, key] with L hL hk ω ζ hζ
    have hn0 : (n L : ℂ) ≠ 0 := by exact_mod_cast (by omega : n L ≠ 0)
    have c0 := hc0 ζ hζ
    have G0 := pow_ne_zero (n L) (hG0 ζ hζ)
    rw [hk ω ζ hζ]
    unfold wron quot
    beta_reduce
    generalize logDeriv c ζ = x
    generalize logDeriv G ζ = y
    generalize G ζ ^ n L = g at G0 ⊢
    field_simp
    ring
end Core

/-! ### The two estimates in the form of the text -/

section Text
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)}
  [∀ L, IsProbabilityMeasure (P L)] {s c : ℂ → ℂ} {t φ T : ℝ} {ε : ℂ} {E : Set ℝ} {Q : ∀ L, Ω L → ℂ → ℂ}
  {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} {h : ℕ → ℕ → ℂ → ℂ} {N : ℕ → ℕ} {D : ℕ} {d : ℂ → ℂ} {f : ℝ → ℝ}

/-- Means bounded by a multiple of a sequence a_L → 0, uniformly on compact sets. -/
theorem MeanZero.of_rate {U : Set ℂ} {g : ∀ L, Ω L → ℂ → ℂ} {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hg : ∀ K : Set ℂ, IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ᶠ L in atTop, ∀ ζ ∈ K, ∫⁻ ω, ‖g L ω ζ‖ₑ ∂P L ≤ ENNReal.ofReal (C * a L)) :
    MeanZero P U g := fun K hK hKU => by
  obtain ⟨C, hC⟩ := hg K hK hKU
  have h1 := ENNReal.tendsto_ofReal (ha.const_mul C)
  rw [mul_zero, ENNReal.ofReal_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun L => zero_le)
    (hC.mono fun L hL => iSup₂_le hL)

/-- Convergence in probability, uniform on compact sets, of functions that are bounded on compact sets implies convergence in
absolute mean, uniform on compact sets. -/
theorem MeanZero.of_prob {U : Set ℂ} {g : ∀ L, Ω L → ℂ → ℂ} (hg : ProbZero P U g)
    (hb : ∀ K : Set ℂ, IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ᶠ L in atTop, ∀ ω, ∀ ζ ∈ K, ‖g L ω ζ‖ ≤ C) : MeanZero P U g :=
  fun K hK hKU => by
  obtain ⟨C, hC⟩ := hb K hK hKU
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have e1 : min (ε/2) 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have e2 : 0 < min (ε/2) 1 := lt_min (ENNReal.half_pos hε.ne') one_pos
  have h1 := hg K hK hKU _ (ENNReal.toReal_pos e2.ne' e1)
  set δ := (min (ε/2) 1).toReal with hδ
  have hδε : ENNReal.ofReal δ ≤ ε/2 := (ENNReal.ofReal_toReal e1).le.trans (min_le_left _ _)
  have h2 : Tendsto (fun L => ENNReal.ofReal C * P L {ω | ∃ ζ ∈ K, δ ≤ ‖g L ω ζ‖}) atTop (𝓝 (ENNReal.ofReal C * 0)) :=
    ENNReal.Tendsto.const_mul h1 (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h2
  filter_upwards [hC, ENNReal.tendsto_nhds_zero.1 h2 (ε/2) (ENNReal.half_pos hε.ne')] with L hL hP
  refine iSup₂_le fun ζ hζ => ?_
  calc ∫⁻ ω, ‖g L ω ζ‖ₑ ∂P L
      ≤ ∫⁻ ω, (ENNReal.ofReal δ + {ω | ∃ ζ ∈ K, δ ≤ ‖g L ω ζ‖}.indicator (fun _ => ENNReal.ofReal C) ω) ∂P L := by
        refine lintegral_mono fun ω => ?_
        rw [← ofReal_norm]
        by_cases hω : ω ∈ {ω | ∃ ζ ∈ K, δ ≤ ‖g L ω ζ‖}
        · rw [indicator_of_mem hω]
          exact le_add_left (ENNReal.ofReal_le_ofReal (hL ω ζ hζ))
        · rw [indicator_of_notMem hω, add_zero]
          exact ENNReal.ofReal_le_ofReal (not_le.1 fun h3 => hω ⟨ζ, hζ, h3⟩).le
    _ = ENNReal.ofReal δ + ENNReal.ofReal C * P L {ω | ∃ ζ ∈ K, δ ≤ ‖g L ω ζ‖} := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_const MeasurableSet.of_discrete]
    _ ≤ ε/2 + ε/2 := add_le_add hδε hP
    _ = ε := ENNReal.add_halves ε

/-- L^{-1/4}√(log L) → 0. -/
theorem rate_tendsto : Tendsto (fun L : ℕ => (L:ℝ) ^ (-(1/4) : ℝ) * √(Real.log L)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ => Real.log x / x ^ (1/2 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero
  have h2 := (Real.continuous_sqrt.tendsto 0).comp (h0.comp tendsto_natCast_atTop_atTop)
  rw [Real.sqrt_zero] at h2
  refine h2.congr fun L => ?_
  have hL : (0:ℝ) ≤ L := Nat.cast_nonneg L
  change √(Real.log L / (L:ℝ) ^ (1/2 : ℝ)) = _
  rw [Real.sqrt_div' _ (Real.rpow_nonneg hL _), Real.sqrt_eq_rpow ((L:ℝ) ^ (1/2 : ℝ)), ← Real.rpow_mul hL, Real.rpow_neg hL,
    div_eq_inv_mul]
  norm_num

/-- **Proposition 3.2 in absolute mean** (04_inversion.tex:161-168, 337-338): sup_{ζ∈K} E_L|p_D(ζ) - 1| → 0 for every compact
subset K of the strip |Im ζ| < T without the excluded lines, where p_D is the function of `EstP`. -/
def EstM (P : ∀ L, Measure (Ω L)) (t φ T : ℝ) (E : Set ℝ) (h : ℕ → ℕ → ℂ → ℂ) (F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ) (D : ℕ) : Prop :=
  MeanZero P (offLines T E) fun L ω ζ => quot (fun w => h L 0 w * h L D w) (F L ω 0 D) (F L ω 1 (D+1)) (shiftD t φ D ζ) - 1

/-- Proposition 3.2 with its rate, |p_D - 1| ≤ Ce^{-γL} on K with probability tending to one, implies (P1). -/
theorem EstP.of_rate (hp : ∀ K : Set ℂ, IsCompact K → K ⊆ offLines T E → ∃ C γ : ℝ, 0 < γ ∧
      Tendsto (fun L => P L {ω | ¬ ∀ ζ ∈ K, ‖quot (fun w => h L 0 w * h L D w) (F L ω 0 D) (F L ω 1 (D+1)) (shiftD t φ D ζ) - 1‖ ≤
        C * Real.exp (-(γ * L))}) atTop (𝓝 0)) :
    EstP P t φ T E h F D := fun K hK hKU ε hε => by
  obtain ⟨C, γ, hγ, h1⟩ := hp K hK hKU
  have h2 : Tendsto (fun L : ℕ => C * Real.exp (-(γ * L))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hγ)).const_mul C
    rwa [mul_zero] at this
  refine prob_mono h1 ?_
  filter_upwards [h2.eventually_lt_const hε] with L hL ω ⟨ζ, hζ, h3⟩ h4
  exact absurd (h3.trans (h4 ζ hζ)) (not_le.2 hL)

/-- (P1) and |p_D| ≤ C on compact sets, C independent of L and of the state, imply E_L|p_D - 1| → 0 uniformly on compact sets.  In
the text p_D is an eigenvalue of a matrix which is bounded in operator norm. -/
theorem EstP.estM (h1 : EstP P t φ T E h F D) (hb : ∀ K : Set ℂ, IsCompact K → K ⊆ offLines T E → ∃ C : ℝ, ∀ᶠ L in atTop,
      ∀ ω, ∀ ζ ∈ K, ‖quot (fun w => h L 0 w * h L D w) (F L ω 0 D) (F L ω 1 (D+1)) (shiftD t φ D ζ)‖ ≤ C) :
    EstM P t φ T E h F D := MeanZero.of_prob h1 fun K hK hKU => by
  obtain ⟨C, hC⟩ := hb K hK hKU
  refine ⟨C + 1, hC.mono fun L hL ω ζ hζ => (norm_sub_le _ _).trans ?_⟩
  rw [norm_one]
  exact add_le_add (hL ω ζ hζ) le_rfl

/-- The means E_L|p_D((B'/B - A'/A)/(2N_L) - d_L)| with functions d_L that converge to d uniformly on compact sets: together with
E_L|p_D - 1| → 0 they give (P2) for d.  In the text d_L = d_D(·;b,z_L) and z_L → z (04_inversion.tex:325-329, 340). -/
theorem EstDer.of_fields {dL : ℕ → ℂ → ℂ} (h1 : EstM P t φ T E h F D)
    (hd : ∀ K : Set ℂ, IsCompact K → K ⊆ offLines T E → TendstoUniformlyOn dL d atTop K)
    (h2 : MeanZero P (offLines T E) fun L ω ζ =>
      wron (fun w => h L 0 w * h L D w) (F L ω 0 D) (F L ω 1 (D+1)) (shiftD t φ D ζ) / (2 * (N L : ℂ)) -
        quot (fun w => h L 0 w * h L D w) (F L ω 0 D) (F L ω 1 (D+1)) (shiftD t φ D ζ) * dL L ζ) :
    EstDer P t φ T E h F D N d := by
  have h3 : ∀ K : Set ℂ, IsCompact K → K ⊆ offLines T E → ∀ δ : ℝ, 0 < δ → ∀ᶠ L in atTop, ∀ ζ ∈ K, ‖dL L ζ - d ζ‖ ≤ δ :=
    fun K hK hKU δ hδ => (Metric.tendstoUniformlyOn_iff.1 (hd K hK hKU) δ hδ).mono fun L hL ζ hζ => by
      rw [← dist_eq_norm, dist_comm]; exact (hL ζ hζ).le
  have k1 := h1.mul_det (φ := fun L ζ => dL L ζ - d ζ) fun K hK hKU => ⟨1, h3 K hK hKU 1 one_pos⟩
  have k2 : MeanZero P (offLines T E) fun L (_ : Ω L) ζ => dL L ζ - d ζ := MeanZero.of_det h3
  exact ((h2.add k1).add k2).congr (Eventually.of_forall fun L ω ζ _ => by ring)

/-- d(·;z_L) → d(·;z) uniformly on compact sets, if d is continuous in both variables and z_L → z. -/
theorem fields_unif {U : Set ℂ} {d : ℝ → ℂ → ℂ} {z : ℝ} {zL : ℕ → ℝ} (hz : Tendsto zL atTop (𝓝 z))
    (hc : ContinuousOn (Function.uncurry d) (univ ×ˢ U)) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) :
    TendstoUniformlyOn (fun L => d (zL L)) (d z) atTop K := fun u hu => by
  obtain ⟨v, hv, h1⟩ := hK.mem_uniformity_of_prod (hc.mono (prod_mono_right hKU)) (mem_univ z) (symm_le_uniformity hu)
  rw [nhdsWithin_univ] at hv
  filter_upwards [hz.eventually hv] with L hL ζ hζ
  exact h1 _ hL ζ hζ

section Row
variable (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (e : Ends) {Q₀ : ℂ → ℂ} (G : MidGeo s c t φ ε E Q₀)
  (hsT : ∀ ζ ∈ Smooth.strip T, s (shiftD t φ D ζ / 2) ≠ 0)
  (hF : ∀ L ω, HolExt (e.h s c (t * Complex.I) L) (Q L ω) t E (F L ω)) (hD : 0 < D)

/-- h_0h_D = c_0c_D(𝗌(u_0)𝗌(u_D))^{rL} in the variable ζ. -/
theorem edge_row (e : Ends) (s c : ℂ → ℂ) (t φ : ℝ) (D L : ℕ) (ζ : ℂ) :
    e.h s c (t * Complex.I) L 0 (shiftD t φ D ζ) * e.h s c (t * Complex.I) L D (shiftD t φ D ζ) =
      c0D e s c t φ D ζ * (edge0 s t φ D ζ * edgeD s t φ D ζ) ^ (e.r * L) := by
  rw [e.h_eq, e.h_eq, Nat.cast_zero, zero_mul, add_zero, mul_pow]
  unfold c0D edge0 edgeD
  ring

include hs hc G hF hD in
/-- The boundary factors and A, B as functions of ζ are holomorphic on the strip without the excluded lines. -/
theorem hol_row : DifferentiableOn ℂ (c0D e s c t φ D) (offLines T E) ∧ (∀ ζ ∈ offLines T E, c0D e s c t φ D ζ ≠ 0) ∧
    (∀ L ω, DifferentiableOn ℂ (fun ζ => F L ω 0 D (shiftD t φ D ζ)) (offLines T E)) ∧
    ∀ L ω, DifferentiableOn ℂ (fun ζ => F L ω 1 (D+1) (shiftD t φ D ζ)) (offLines T E) := by
  have hη : conj ((t : ℂ) * Complex.I) = -(t * Complex.I) := by rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have m1 : MapsTo (shiftD t φ D) (offLines T E) {w | w.re ∉ E} := fun ζ hζ => by
    change (shiftD t φ D ζ).re ∉ E
    rw [shiftD_re]; exact hζ.2
  have c1 := fun j => c₀_good e hs hc (G.sym.s_im hη) (U := {w | w.re ∉ E}) (fun w hw => G.reg w hw) j
  have da : DifferentiableOn ℂ (shiftD t φ D) (offLines T E) := by unfold shiftD; fun_prop
  exact ⟨((c1 0).2.comp da m1).mul ((c1 D).2.comp da m1), fun ζ hζ => mul_ne_zero ((c1 0).1 _ (m1 hζ)) ((c1 D).1 _ (m1 hζ)),
    fun L ω => ((hF L ω).hol 0 D hD).comp da m1, fun L ω => ((hF L ω).hol 1 (D+1) (by omega)).comp da m1⟩

/-- p_D as a function of ζ. -/
theorem quot_row (L : ℕ) (A B : ℂ → ℂ) (ζ : ℂ) :
    quot (fun w => e.h s c (t * Complex.I) L 0 w * e.h s c (t * Complex.I) L D w) A B (shiftD t φ D ζ) =
      quot (fun ζ => c0D e s c t φ D ζ * (edge0 s t φ D ζ * edgeD s t φ D ζ) ^ (e.r * L)) (fun ζ => A (shiftD t φ D ζ))
        (fun ζ => B (shiftD t φ D ζ)) ζ := by
  unfold quot; beta_reduce; rw [← edge_row]

theorem deriv_shiftD (A : ℂ → ℂ) (ζ : ℂ) : deriv (fun ζ => A (shiftD t φ D ζ)) ζ = deriv A (shiftD t φ D ζ) := by
  unfold shiftD; exact deriv_comp_add_const _ _ _

include hs hc G hsT hF hD

/-- **Proposition 3.2 in absolute mean implies (P1)**, by the submean inequality. -/
theorem EstM.estP (h1 : EstM P t φ T E (fun L => e.h s c (t * Complex.I) L) F D) :
    EstP P t φ T E (fun L => e.h s c (t * Complex.I) L) F D := by
  obtain ⟨b1, b2, b3, b4⟩ := hol_row (T := T) hs hc e G hF hD
  obtain ⟨a1, a2, a3, a4, -⟩ := edges_row hs G hsT
  have hsub := offLines_sub T E
  refine h1.prob (offLines_open T G.closed) fun L ω => ?_
  refine DifferentiableOn.sub_const (DifferentiableOn.congr (f := fun ζ => quot (fun ζ => c0D e s c t φ D ζ *
    (edge0 s t φ D ζ * edgeD s t φ D ζ) ^ (e.r * L)) (fun ζ => F L ω 0 D (shiftD t φ D ζ))
      (fun ζ => F L ω 1 (D+1) (shiftD t φ D ζ)) ζ) ?_ fun ζ _ => quot_row e L _ _ ζ) 1
  exact ((b3 L ω).mul (b4 L ω)).div (b1.mul ((a1.mul a2).pow _).differentiableOn) fun ζ hζ =>
    mul_ne_zero (b2 ζ hζ) (pow_ne_zero _ (mul_ne_zero (a3 ζ (hsub hζ)) (a4 ζ (hsub hζ))))

/-- **(P1)-(P3) from the statements of the text.**  Let E_L|p_D - 1| → 0 uniformly on compact subsets of the strip without the
excluded lines (Proposition 3.2), and let E_L|p_D((B'/B - A'/A)/(2N_L) - d_D(·;b,z_L))| ≤ CL^{-1/4}√(log L) on every such set, for
z_L → z.  On the strip without the excluded lines let d_D(ζ;b,z') be continuous in z' and ζ, and at z' = z holomorphic in ζ, and
let Im d_D(x;b,z) = πf_D(x) for the real x ∉ E.  Then (P1), (P2) and (P3) hold with the function d_D(·;b,z). -/
theorem SecEst.of_text {d : ℝ → ℂ → ℂ} {z : ℝ} {zL : ℕ → ℝ} (hz : Tendsto zL atTop (𝓝 z))
    (hd : ContinuousOn (Function.uncurry d) (univ ×ˢ offLines T E)) (hh : DifferentiableOn ℂ (d z) (offLines T E))
    (h1 : EstM P t φ T E (fun L => e.h s c (t * Complex.I) L) F D)
    (h2 : ∀ K : Set ℂ, IsCompact K → K ⊆ offLines T E → ∃ C : ℝ, ∀ᶠ L : ℕ in atTop, ∀ ζ ∈ K, ∫⁻ ω,
      ‖wron (fun w => e.h s c (t * Complex.I) L 0 w * e.h s c (t * Complex.I) L D w) (F L ω 0 D) (F L ω 1 (D+1))
          (shiftD t φ D ζ) / (2 * (N L : ℂ)) -
        quot (fun w => e.h s c (t * Complex.I) L 0 w * e.h s c (t * Complex.I) L D w) (F L ω 0 D) (F L ω 1 (D+1))
          (shiftD t φ D ζ) * d (zL L) ζ‖ₑ ∂P L ≤
        ENNReal.ofReal (C * ((L:ℝ) ^ (-(1/4) : ℝ) * √(Real.log L))))
    (h3 : ∀ x : ℝ, x ∉ E → (d z x).im = π * f x) :
    SecEst P t φ T E (fun L => e.h s c (t * Complex.I) L) F N D f (d z) where
  p1 := h1.estP hs hc e G hsT hF hD
  hol := hh
  p2 := EstDer.of_fields h1 (fun _ hK hKU => fields_unif hz hd hK hKU) (MeanZero.of_rate rate_tendsto h2)
  p3 := h3

/-- **(3.14) multiplied by p_D, in absolute mean** (04_inversion.tex:337-346).  Let E_L|p_D - 1| → 0 and (P2) hold.  Then
p_DB'/(rLB) → G_D'/(2G_D) + d and p_DA'/(rLA) → G_D'/(2G_D) - d in absolute mean, uniformly on compact subsets of the strip
without the excluded lines, where p_DB'/B = AB'/(h_0h_D) and p_DA'/A = A'B/(h_0h_D). -/
theorem eq_314_mean (hd : ContinuousOn d (offLines T E)) (h1 : EstM P t φ T E (fun L => e.h s c (t * Complex.I) L) F D)
    (h2 : EstDer P t φ T E (fun L => e.h s c (t * Complex.I) L) F D (fun L => e.r * L) d) :
    (MeanZero P (offLines T E) fun L ω ζ => F L ω 0 D (shiftD t φ D ζ) * deriv (F L ω 1 (D+1)) (shiftD t φ D ζ) /
      (e.h s c (t * Complex.I) L 0 (shiftD t φ D ζ) * e.h s c (t * Complex.I) L D (shiftD t φ D ζ)) / (e.r * L : ℕ) -
        (logDeriv (fun ζ => edge0 s t φ D ζ * edgeD s t φ D ζ) ζ / 2 + d ζ)) ∧
    MeanZero P (offLines T E) fun L ω ζ => deriv (F L ω 0 D) (shiftD t φ D ζ) * F L ω 1 (D+1) (shiftD t φ D ζ) /
      (e.h s c (t * Complex.I) L 0 (shiftD t φ D ζ) * e.h s c (t * Complex.I) L D (shiftD t φ D ζ)) / (e.r * L : ℕ) -
        (logDeriv (fun ζ => edge0 s t φ D ζ * edgeD s t φ D ζ) ζ / 2 - d ζ) := by
  obtain ⟨b1, b2, b3, b4⟩ := hol_row (T := T) hs hc e G hF hD
  obtain ⟨a1, a2, a3, a4, -⟩ := edges_row hs G hsT
  have hsub := offLines_sub T E
  have hG : DifferentiableOn ℂ (fun ζ => edge0 s t φ D ζ * edgeD s t φ D ζ) (offLines T E) := (a1.mul a2).differentiableOn
  have key := split_mean (P := P) (n := fun L => e.r * L) (offLines_open T G.closed) b1 b2 hG
    (fun ζ hζ => mul_ne_zero (a3 ζ (hsub hζ)) (a4 ζ (hsub hζ))) hd e.tendsto_rL b3 b4
    (h1.congr (Eventually.of_forall fun L ω ζ _ => by rw [quot_row]))
    (h2.congr (Eventually.of_forall fun L ω ζ _ => by
      rw [quot_row]
      unfold wron; beta_reduce
      rw [edge_row, deriv_shiftD, deriv_shiftD]))
  refine ⟨key.1.congr (Eventually.of_forall fun L ω ζ _ => ?_), key.2.congr (Eventually.of_forall fun L ω ζ _ => ?_)⟩
  · rw [edge_row, deriv_shiftD]
  · rw [edge_row, deriv_shiftD]

end Row
end Text

#print axioms MeanZero.deriv
#print axioms split_mean
#print axioms EstP.of_rate
#print axioms EstP.estM
#print axioms EstDer.of_fields
#print axioms EstM.estP
#print axioms SecEst.of_text
#print axioms eq_314_mean
end XXZ.AnnalsGibbs.TBA.Inv
end
