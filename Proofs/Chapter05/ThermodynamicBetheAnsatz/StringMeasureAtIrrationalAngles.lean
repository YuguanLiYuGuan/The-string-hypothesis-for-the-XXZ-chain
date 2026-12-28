import AnnalsGibbs.ClaudeTBAModes
import AnnalsGibbs.ClaudeTBAScatS

/-!
The right side of (1.6) at irrational angles from (5.3).  The string measure has the modes of `modes`, for every
irrational α ∈ (0,1/2).  A measure satisfying (5.3) for all rows therefore agrees with it in all modes e^{inθ+iqx}
with n ≠ 0.  The two then differ by products of the uniform measure of the phase with measures on the line, which
vanish on the countably many phases of the strings.  Comparison of the masses gives equality.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Species Raw

variable {α : ℝ} {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ} {μ : Measure Cyl} {I : ℕ → ℝ → ℝ → ℝ}

/-! ### The modes of the strings -/

theorem tele (n : ℤ) (c a : ℝ) : ∀ k : ℕ, (2 * (Real.sin (n * a) : ℂ) * Complex.I) *
    ∑ r ∈ Finset.Icc 1 k, Complex.exp (n * ((-c + (2 * (r:ℝ) - 1) * a : ℝ) : ℂ) * Complex.I) =
      Complex.exp (n * ((-c + 2 * (k:ℝ) * a : ℝ) : ℂ) * Complex.I) - Complex.exp (n * ((-c : ℝ) : ℂ) * Complex.I)
  | 0 => by simp
  | k+1 => by
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, tele n c a k]
    have h1 : 2 * (Real.sin (n * a) : ℂ) * Complex.I = Complex.exp (n * a * Complex.I) - Complex.exp (-(n * a * Complex.I)) := by
      have h2 : Complex.exp (n * a * Complex.I) = Complex.cos (n * a) + Complex.sin (n * a) * Complex.I := Complex.exp_mul_I _
      have h3 : Complex.exp (-(n * a * Complex.I)) = Complex.cos (n * a) - Complex.sin (n * a) * Complex.I := by
        rw [show -((n:ℂ) * a * Complex.I) = (-(n * a)) * Complex.I by ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
        ring
      rw [h2, h3]; push_cast; ring
    rw [h1, sub_mul, ← Complex.exp_add, ← Complex.exp_add]
    have e1 : (n * a * Complex.I + n * ((-c + (2 * ((k+1 : ℕ):ℝ) - 1) * a : ℝ) : ℂ) * Complex.I : ℂ) =
        n * ((-c + 2 * ((k+1 : ℕ):ℝ) * a : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have e2 : (-(n * a * Complex.I) + n * ((-c + (2 * ((k+1 : ℕ):ℝ) - 1) * a : ℝ) : ℂ) * Complex.I : ℂ) =
        n * ((-c + 2 * (k:ℝ) * a : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e1, e2]; ring

/-- sin(na) Σ_{r=1}^{u} e^{inθ_r} = sin(nπ(1 - σA)) for the angles θ_r of Definition 1.1. -/
theorem spec_mode (α : ℝ) (i : Species) (n : ℤ) : (Real.sin (n * (π*α)) : ℂ) *
    ∑ r ∈ Finset.Icc 1 (i.len α), ek n ((angle α i r : ℝ) : Circ) = (Real.sin (n * (π * (1 - i.sg α * i.wid α))) : ℂ) := by
  obtain ⟨m, hm⟩ := i.phase_int (α := α)
  set c := π * (1 - i.sg α * i.wid α) with hc
  have h1 := tele n c (π*α) (i.len α)
  have h2 : ∀ r : ℕ, ek n ((angle α i r : ℝ) : Circ) = Complex.exp (n * ((-c + (2 * (r:ℝ) - 1) * (π*α) : ℝ) : ℂ) * Complex.I) :=
    fun r => ek_coe n _
  simp only [h2]
  have h3 : -c + 2 * (i.len α : ℝ) * (π*α) = c - 2 * (m * π) := by
    rw [← hm]; unfold phase; ring
  have h4 : Complex.exp (n * ((c - 2 * (m * π) : ℝ) : ℂ) * Complex.I) = Complex.exp (n * (c : ℂ) * Complex.I) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-(n*m), by push_cast; ring⟩
  rw [h3, h4] at h1
  have h5 : Complex.exp (n * (c : ℂ) * Complex.I) - Complex.exp (n * ((-c : ℝ) : ℂ) * Complex.I) =
      2 * (Real.sin (n * c) : ℂ) * Complex.I := by
    have := ek_neg_coe n c
    rwa [← AddCircle.coe_neg, ek_coe, ek_coe] at this
  rw [h5] at h1
  have h6 : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  refine mul_left_cancel₀ h6 ?_
  rw [show (2 * Complex.I : ℂ) * (Real.sin (n * c) : ℂ) = 2 * (Real.sin (n * c) : ℂ) * Complex.I by ring, ← h1]
  ring

/-- The string measure of (1.6) in the coordinates (θ,x). -/
def strS (α : ℝ) (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) : Measure (Circ × ℝ) := (Plane.target α ⊤ ρ τ).map Prod.swap

theorem target_fin (hL : IsLen α ⊤) (C : Plane.Competitor α ⊤ T ρ τ) : IsFiniteMeasure (Plane.target α ⊤ ρ τ) :=
  strT_finite (Dn_of_competitor hL C) fun i r => by fun_prop

theorem strS_fin (hL : IsLen α ⊤) (C : Plane.Competitor α ⊤ T ρ τ) : IsFiniteMeasure (strS α ρ τ) := by
  haveI := target_fin hL C
  unfold strS
  infer_instance

theorem strS_modes (hL : IsLen α ⊤) (C : Plane.Competitor α ⊤ T ρ τ) (n : ℤ) (q : ℝ) :
    (Real.sin (n * (π*α)) : ℂ) * ∫ p, circChars.wave n q p ∂(strS α ρ τ) = -(Real.cos (n * π) : ℂ) *
      ∑' j : ℕ, (((row α (j+1)).σ * Real.sin (n * (π * (row α (j+1)).A)) : ℝ) : ℂ) * ft (ρ (j+1)) q := by
  have hw := circChars.continuous_wave n q
  have hf : Measurable fun y : ℝ × Circ => circChars.wave n q (Prod.swap y) := hw.measurable.comp measurable_swap
  have h1 := strT_hasSum (Dn_of_competitor hL C) (pt := fun i r x => (x, ((angle α i.1 r : ℝ) : Circ)))
    (fun i r => by fun_prop) hf (C := 1) (fun p => (circChars.norm_wave n q _).le)
  have h2 : ∀ i : Sp ⊤, (Real.sin (n * (π*α)) : ℂ) * ∑ r ∈ Finset.Icc 1 (i.1.len α), ∫ x, (spd ρ τ i.1 x : ℂ) *
      circChars.wave n q (Prod.swap (x, ((angle α i.1 r : ℝ) : Circ))) =
        (Real.sin (n * (π * (1 - i.1.sg α * i.1.wid α))) : ℂ) * ft (spd ρ τ i.1) q := by
    intro i
    rw [← spec_mode, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold ft
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (spd ρ τ i.1 x : ℂ) * (ek n ((angle α i.1 r : ℝ) : Circ) * Complex.exp (q * x * Complex.I)) =
      ek n ((angle α i.1 r : ℝ) : Circ) * (Complex.exp (q * x * Complex.I) * (spd ρ τ i.1 x : ℂ))
    ring
  have h3 := h1.mul_left (Real.sin (n * (π*α)) : ℂ)
  simp only [h2] at h3
  have h4 := (spTop.hasSum_iff).2 h3
  have h5 : ∫ p, circChars.wave n q p ∂(strS α ρ τ) = ∫ y, circChars.wave n q (Prod.swap y) ∂(Plane.target α ⊤ ρ τ) :=
    integral_map measurable_swap.aemeasurable hw.aestronglyMeasurable
  rw [h5]
  have h6 := h4.tsum_eq
  refine (h6.symm.trans ?_)
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  change (Real.sin (n * (π * (1 - (row α (j+1)).σ * (row α (j+1)).A))) : ℂ) * ft (ρ (j+1)) q = _
  have h7 : Real.sin (n * (π * (1 - (row α (j+1)).σ * (row α (j+1)).A))) =
      -Real.cos (n * π) * ((row α (j+1)).σ * Real.sin (n * (π * (row α (j+1)).A))) := by
    rcases sg_cases α (j+1) with h | h <;> rw [h]
    · rw [show (n:ℝ) * (π * (1 - 1 * (row α (j+1)).A)) = n * π - n * (π * (row α (j+1)).A) by ring, Real.sin_sub, Real.sin_int_mul_pi]
      ring
    · rw [show (n:ℝ) * (π * (1 - (-1) * (row α (j+1)).A)) = n * π + n * (π * (row α (j+1)).A) by ring, Real.sin_add, Real.sin_int_mul_pi]
      ring
  rw [h7]; push_cast; ring

/-! ### Irrationality -/

/-- An infinite table belongs to an irrational α: sin(nπα) ≠ 0 for n ≠ 0. -/
theorem sin_ne (hL : IsLen α ⊤) {n : ℤ} (hn : n ≠ 0) : Real.sin (n * (π*α)) ≠ 0 := by
  have hπ := Real.pi_pos
  intro h
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h
  have h1 : (n:ℝ) * α = m := by
    have : (m:ℝ) * π = (n * α) * π := by rw [hm]; ring
    exact (mul_right_cancel₀ hπ.ne' this).symm
  have hn' : 0 < |(n:ℝ)| := abs_pos.2 (by exact_mod_cast hn)
  obtain ⟨r, hr⟩ := exists_A_lt hL (show 0 < 1 / |(n:ℝ)| by positivity)
  obtain ⟨k, hk⟩ := (Plane.phase_int α (r+1)).1
  have hI := (hL.adm (show 1 ≤ r+1 by omega) le_top).inv (r+1) le_rfl
  have hA : 0 < (row α (r+1)).A := hI.c_pos.trans_le hI.c_le
  have h2 : (n:ℝ) * ((row α (r+1)).σ * (row α (r+1)).A) = ((n * k - (row α (r+1)).u * m : ℤ) : ℝ) := by
    push_cast
    rw [← h1, ← hk]; ring
  have h3 : |(n:ℝ) * ((row α (r+1)).σ * (row α (r+1)).A)| = |(n:ℝ)| * (row α (r+1)).A := by
    rw [abs_mul, abs_mul, abs_of_pos hA]
    rcases sg_cases α (r+1) with h | h <;> rw [h] <;> norm_num
  have h4 : 0 < |((n * k - (row α (r+1)).u * m : ℤ) : ℝ)| := by rw [← h2, h3]; positivity
  have h5 : (1:ℝ) ≤ |((n * k - (row α (r+1)).u * m : ℤ) : ℝ)| := by
    have : 0 < |(n * k - (row α (r+1)).u * m : ℤ)| := by exact_mod_cast h4
    exact_mod_cast this
  rw [← h2, h3] at h5
  rw [lt_div_iff₀ hn'] at hr
  linarith

/-! ### Comparison of measures with the same modes n ≠ 0 -/

theorem wave_cont (m : Measure (Circ × ℝ)) [IsFiniteMeasure m] (n : ℤ) : Continuous fun q : ℝ => ∫ p, circChars.wave n q p ∂m := by
  refine continuous_of_dominated (bound := fun _ => 1) (fun q => (circChars.continuous_wave n q).aestronglyMeasurable)
    (fun q => Eventually.of_forall fun p => (circChars.norm_wave n q p).le) (integrable_const _) (Eventually.of_forall fun p => ?_)
  change Continuous fun q : ℝ => ek n p.1 * Complex.exp (q * p.2 * Complex.I)
  fun_prop

/-- Measures with the same modes n ≠ 0 agree on F × ℝ for every countable set F of phases. -/
theorem agree_on {m m' : Measure (Circ × ℝ)} [IsFiniteMeasure m] [IsFiniteMeasure m']
    (h : ∀ n : ℤ, n ≠ 0 → ∀ q, ∫ p, circChars.wave n q p ∂m = ∫ p, circChars.wave n q p ∂m') {F : Set Circ} (hF : F.Countable)
    {E : Set (Circ × ℝ)} (hE : MeasurableSet E) (hEF : E ⊆ F ×ˢ univ) : m E = m' E := by
  have hπ := Real.pi_pos
  have h2π : (0:ℝ) < 2 * π := by positivity
  set ϑ : Measure Circ := volume with hϑ
  have hprod : ∀ (m₁ : Measure (Circ × ℝ)) [IsFiniteMeasure m₁] (n : ℤ) (q : ℝ),
      ∫ p, circChars.wave n q p ∂(ϑ.prod (m₁.map Prod.snd)) = if n = 0 then ((2*π : ℝ) : ℂ) * ∫ p, circChars.wave 0 q p ∂m₁ else 0 := by
    intro m₁ _ n q
    have e1 : ∀ p : Circ × ℝ, circChars.wave n q p = ek n p.1 * Complex.exp (q * p.2 * Complex.I) := fun _ => rfl
    simp only [e1]
    rw [integral_prod_mul (fun θ => ek n θ) (fun x : ℝ => Complex.exp (q * x * Complex.I)), hϑ, integral_ek]
    split_ifs with hn
    · have e2 : ∫ p, circChars.wave 0 q p ∂m₁ = ∫ x : ℝ, Complex.exp (q * x * Complex.I) ∂(m₁.map Prod.snd) := by
        rw [integral_map measurable_snd.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        change ek 0 p.1 * _ = _
        rw [show ek 0 p.1 = 1 from fourier_zero, one_mul]
      rw [e2]
    · rw [zero_mul]
  have hc : ENNReal.ofReal (2*π) ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact h2π
  have hc' : ENNReal.ofReal (2*π) ≠ ⊤ := ENNReal.ofReal_ne_top
  haveI f1 : IsFiniteMeasure (ENNReal.ofReal (2*π) • m) := Measure.smul_finite m hc'
  haveI f2 : IsFiniteMeasure (ENNReal.ofReal (2*π) • m') := Measure.smul_finite m' hc'
  have key : ENNReal.ofReal (2*π) • m + ϑ.prod (m'.map Prod.snd) = ENNReal.ofReal (2*π) • m' + ϑ.prod (m.map Prod.snd) := by
    refine circChars.ext_measure fun (n : ℤ) q => ?_
    have hi : ∀ (m₁ : Measure (Circ × ℝ)) [IsFiniteMeasure m₁], Integrable (circChars.wave n q) m₁ := fun m₁ _ =>
      (integrable_const (1:ℝ)).mono' (circChars.continuous_wave n q).aestronglyMeasurable
        (Eventually.of_forall fun p => (circChars.norm_wave n q p).le)
    rw [integral_add_measure (hi _) (hi _), integral_add_measure (hi _) (hi _), integral_smul_measure, integral_smul_measure,
      hprod m' n q, hprod m n q, ENNReal.toReal_ofReal h2π.le]
    split_ifs with hn
    · have hn' : n = 0 := hn
      subst hn'
      rw [Complex.real_smul, Complex.real_smul]
      exact add_comm _ _
    · rw [h n hn q]
  have hz : ∀ (m₁ : Measure (Circ × ℝ)) [IsFiniteMeasure m₁], (ϑ.prod (m₁.map Prod.snd)) E = 0 := by
    intro m₁ _
    refine measure_mono_null hEF ?_
    rw [Measure.prod_prod, hF.measure_zero, zero_mul]
  have h1 := congrArg (fun ν : Measure (Circ × ℝ) => ν E) key
  simp only [add_apply, smul_apply, smul_eq_mul] at h1
  rw [hz m, hz m', add_zero, add_zero] at h1
  exact (ENNReal.mul_right_inj hc hc').1 h1

/-! ### Identification -/

/-- The set of the phases of all strings. -/
def phases (α : ℝ) : Set Circ := range fun s : Sp ⊤ × ℕ => ((angle α s.1.1 s.2 : ℝ) : Circ)

theorem countable_phases (α : ℝ) : (phases α).Countable := by
  haveI : Countable (Sp ⊤) := spTop.symm.injective.countable
  exact countable_range _

theorem strS_phases (α : ℝ) (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) : strS α ρ τ (phases α ×ˢ univ)ᶜ = 0 := by
  have hS : MeasurableSet (phases α ×ˢ (univ : Set ℝ))ᶜ := ((countable_phases α).measurableSet.prod MeasurableSet.univ).compl
  unfold strS Plane.target strT
  rw [Measure.map_apply measurable_swap hS, Measure.sum_apply _ (measurable_swap hS), tsum_eq_zero_iff]
  intro i
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [Measure.map_apply (by fun_prop) (measurable_swap hS)]
  have e : (fun x : ℝ => (x, ((angle α i.1 r : ℝ) : Circ))) ⁻¹' (Prod.swap ⁻¹' (phases α ×ˢ (univ : Set ℝ))ᶜ) = ∅ := by
    ext x
    simp only [mem_preimage, mem_compl_iff, mem_prod, mem_univ, and_true, mem_empty_iff_false, iff_false, not_not]
    exact ⟨(i, r), rfl⟩
  rw [e, measure_empty]

/-- The string measure has mass Σ_j u_j ∫ρ_j. -/
theorem target_real (hL : IsLen α ⊤) (C : Plane.Competitor α ⊤ T ρ τ) : (Plane.target α ⊤ ρ τ).real univ = nuS α ⊤ ρ τ := by
  have h3 := strT_univ (Dn_of_competitor hL C) (pt := fun i r x => (x, ((angle α i.1 r : ℝ) : Circ))) (fun i r => by fun_prop)
  have h5 : HasSum (fun i : Sp ⊤ => (i.1.len α : ℝ) * ∫ x, spd ρ τ i.1 x) (nuS α ⊤ ρ τ) := (spTop.hasSum_iff).1 (C.hasSum_nu hL)
  rw [h5.tsum_eq] at h3
  change (strT volume _ _ _ univ).toReal = _
  rw [h3, ENNReal.toReal_ofReal]
  refine h5.nonneg fun i => ?_
  obtain ⟨j, rfl⟩ := spTop.surjective i
  exact mul_nonneg (Nat.cast_nonneg _) (C.ρ_nonneg (show 1 ≤ j+1 by omega) le_top)

/-- As `strings_of_diff`, from the relations at the lengths D_r in the form `DRow`. -/
theorem strings_of_rows [IsFiniteMeasure μ] (hL : IsLen α ⊤) (C : Plane.Competitor α ⊤ T ρ τ) (hD : ∀ r, 1 ≤ r → DRow α (Plane.holes ⊤ T ρ τ) μ r)
    (hμ : μ.map reflCyl = μ) (hm : μ.real univ ≤ nuS α ⊤ ρ τ) :
    μ = (Plane.target α ⊤ ρ τ).map fun p => (Sum.inl (p.2, p.1) : Cyl) := by
  haveI := target_fin hL C
  haveI := strS_fin hL C
  have h1 : ∀ n : ℤ, n ≠ 0 → ∀ q, ∫ p, circChars.wave n q p ∂(mC μ) = ∫ p, circChars.wave n q p ∂(strS α ρ τ) := by
    intro n hn
    have hs : (Real.sin (n * (π*α)) : ℂ) ≠ 0 := by exact_mod_cast sin_ne hL hn
    refine congrFun (Continuous.ext_on (dense_compl_singleton (0:ℝ)) (wave_cont _ n) (wave_cont _ n) fun q hq => ?_)
    refine mul_left_cancel₀ hs ?_
    beta_reduce
    rw [modes hL C hD hμ hn hq, strS_modes hL C]
  set S : Set (Circ × ℝ) := phases α ×ˢ univ with hSdef
  have hS : MeasurableSet S := (countable_phases α).measurableSet.prod MeasurableSet.univ
  have h2 : strS α ρ τ ≤ mC μ := by
    refine Measure.le_intro fun E hE _ => ?_
    have h3 := measure_inter_add_sdiff (μ := strS α ρ τ) E hS
    have h4 : strS α ρ τ (E \ S) = 0 := measure_mono_null (fun p hp => hp.2) (strS_phases α ρ τ)
    rw [h4, add_zero] at h3
    rw [← h3, ← agree_on h1 (countable_phases α) (hE.inter hS) inter_subset_right]
    exact measure_mono inter_subset_left
  have hν : (strS α ρ τ).real univ = nuS α ⊤ ρ τ := by
    unfold strS
    rw [measureReal_def, Measure.map_apply measurable_swap MeasurableSet.univ, preimage_univ]
    exact target_real hL C
  have h3 : (strS α ρ τ).real univ ≤ (mC μ).real univ := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (h2 univ)
  have h4 := cyl_mass (μ := μ)
  have p1 := measureReal_nonneg (μ := μ) (s := {Sum.inr true})
  have p2 := measureReal_nonneg (μ := μ) (s := {Sum.inr false})
  have e1 : μ {Sum.inr true} = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (by linarith)
  have e2 : μ {Sum.inr false} = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (by linarith)
  have e3 : strS α ρ τ = mC μ := by
    refine Measure.eq_of_le_of_measure_univ_eq h2 ?_
    refine (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
    linarith
  conv_lhs => rw [cyl_split μ, e1, e2, zero_smul, zero_smul, add_zero, add_zero, ← e3]
  unfold strS
  rw [Measure.map_map measurable_inl measurable_swap]
  rfl

/-- **(1.6) at irrational angles from (5.3).**  Let α be irrational, 0 < α ≤ 1/2, that is, let the table be infinite.  Let (T,ρ)
satisfy the density equation (4.22) with 0 ≤ ρ_j ≤ T_j, with holes H_j continuous, bounded and with integrable transforms, and let
I_{D_j} be the functions of (4.28).  Let μ be a finite measure on the cylinder x + iθ, θ ∈ ℝ/2πℤ, with its two ends, invariant
under complex conjugation, of mass at most Σ_j u_j ∫ρ_j, and let its potential satisfy (5.3) for the lengths D_j of all rows.
Then μ = Σ_j Σ_{r=1}^{u_j} (x ↦ x + iθ_{j,r})_*(ρ_j dx), without mass at the ends. -/
theorem strings_of_diff [IsFiniteMeasure μ] (hL : IsLen α ⊤) (C : Plane.Competitor α ⊤ T ρ τ) (hr : Reg ⊤ (Plane.holes ⊤ T ρ τ))
    (hI : Prim ⊤ α (Plane.holes ⊤ T ρ τ) I)
    (hμ : μ.map reflCyl = μ) (hm : μ.real univ ≤ nuS α ⊤ ρ τ) (h : Diff ⊤ α I μ) :
    μ = (Plane.target α ⊤ ρ τ).map fun p => (Sum.inl (p.2, p.1) : Cyl) :=
  strings_of_rows hL C (fun r h1 => dRow hL hr hI h h1 le_top) hμ hm

#print axioms strS_modes
#print axioms sin_ne
#print axioms agree_on
#print axioms strings_of_rows
#print axioms strings_of_diff
end XXZ.AnnalsGibbs.TBA.Ang
end
