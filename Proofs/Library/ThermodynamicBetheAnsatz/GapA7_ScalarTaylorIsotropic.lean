import AnnalsGibbs.ClaudeTBAElimA
import Mathlib.Analysis.Complex.Liouville

/-!
Two uniform statements on the scalar factors of Section 4.2 for Δ ≥ 1.

The values (3.23) of the transfer eigenvalues at zero displacement satisfy |𝒯_D(x; 0)| ≥ χ_D (c' U_D)^n for |Im x| ≤ t and all D
not smaller than the dimensions of the pairs, with n = 2 Σ (d - 1), U_D = D + |Re x| on the line and U_D = e^{Dt/2} on the circle
(07_thermal.tex:22-27).

For a pair of fixed dimension k + 1 with real centre the contributions R_j and B_j of the removed factors to δh_j and δl_j are
holomorphic in the displacement λ on one disc and have modulus at most one there, for every row j and every real rapidity.  By
Cauchy's estimate their Taylor coefficients at λ = 0 are bounded uniformly in the row and in the rapidity (07_thermal.tex:77-81).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology Real Nat

namespace XXZ.AnnalsGibbs.TBA.Column
open Raw

variable {ϕ : ℂ → ℂ} {ι : Type*} [Fintype ι] {k : ι → ℕ} {c : ι → ℝ}

/-! ### Lower bounds of the scalar factors -/

/-- If all scalar factors in (3.23) have modulus at least w, the product has modulus at least w^n, n = 2 Σ (d - 1). -/
theorem vac_lower {η : ℂ} {D : ℕ} {y : ℂ} {w : ℝ} (hw : 0 ≤ w)
    (h : ∀ ν, ∀ i < k ν, w ≤ ‖ϕ (c ν - y + D * η + ((k ν:ℂ) - 1 - 2 * (i:ℂ)) * η)‖ ∧
      w ≤ ‖ϕ (c ν - y - D * η + ((k ν:ℂ) - 1 - 2 * (i:ℂ)) * η)‖) :
    w ^ (2 * ∑ ν, k ν) ≤ ‖∏ ν, Qs ϕ η (k ν) (c ν - y + D * η) * Qs ϕ η (k ν) (c ν - y - D * η)‖ := by
  rw [norm_prod, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun ν _ => by positivity) fun ν _ => ?_
  rw [norm_mul, two_mul, pow_add]
  have e : ∀ u : ℂ, (∀ i < k ν, w ≤ ‖ϕ (u + ((k ν:ℂ) - 1 - 2 * (i:ℂ)) * η)‖) → w ^ k ν ≤ ‖Qs ϕ η (k ν) u‖ := fun u hu => by
    unfold Qs
    rw [norm_prod]
    calc w ^ k ν = ∏ i ∈ range (k ν), w := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hw) fun i hi => hu i (Finset.mem_range.1 hi)
  exact mul_le_mul (e _ fun i hi => (h ν i hi).1) (e _ fun i hi => (h ν i hi).2) (by positivity) (norm_nonneg _)

theorem im_shift {t : ℝ} (ht : 0 < t) {k i : ℕ} (D : ℕ) (hi : i < k) (c : ℝ) {y : ℂ} (hy : |y.im| ≤ t) :
    ((D:ℝ) - k) * t ≤ |((c:ℂ) - y + D * (t * Complex.I) + ((k:ℂ) - 1 - 2 * (i:ℂ)) * (t * Complex.I)).im| ∧
      ((D:ℝ) - k) * t ≤ |((c:ℂ) - y - D * (t * Complex.I) + ((k:ℂ) - 1 - 2 * (i:ℂ)) * (t * Complex.I)).im| := by
  have h1 := abs_le.1 hy
  have hi' : (i:ℝ) + 1 ≤ k := by exact_mod_cast hi
  have h0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have e1 : ((c:ℂ) - y + D * (t * Complex.I) + ((k:ℂ) - 1 - 2 * (i:ℂ)) * (t * Complex.I)).im =
      -y.im + D * t + ((k:ℝ) - 1 - 2 * i) * t := by simp
  have e2 : ((c:ℂ) - y - D * (t * Complex.I) + ((k:ℂ) - 1 - 2 * (i:ℂ)) * (t * Complex.I)).im =
      -y.im - D * t + ((k:ℝ) - 1 - 2 * i) * t := by simp
  rw [e1, e2]
  constructor
  · refine le_trans ?_ (le_abs_self _)
    nlinarith
  · refine le_trans ?_ (neg_le_abs _)
    nlinarith

theorem re_shift {t : ℝ} (k D i : ℕ) (c : ℝ) (y : ℂ) :
    ((c:ℂ) - y + D * (t * Complex.I) + ((k:ℂ) - 1 - 2 * (i:ℂ)) * (t * Complex.I)).re = c - y.re ∧
      ((c:ℂ) - y - D * (t * Complex.I) + ((k:ℂ) - 1 - 2 * (i:ℂ)) * (t * Complex.I)).re = c - y.re := by
  constructor <;> simp

/-- On the line every factor of (3.23) is at least c' (D + |Re y|) for D ≥ d. -/
theorem low_R {t : ℝ} (ht : 0 < t) (k : ℕ) (c : ℝ) : ∃ c' : ℝ, 0 < c' ∧ ∀ D : ℕ, k + 1 ≤ D → ∀ y : ℂ, |y.im| ≤ t → ∀ i < k,
    c' * (D + |y.re|) ≤ ‖phiR (c - y + D * (t * Complex.I) + ((k:ℂ) - 1 - 2 * (i:ℂ)) * (t * Complex.I))‖ ∧
    c' * (D + |y.re|) ≤ ‖phiR (c - y - D * (t * Complex.I) + ((k:ℂ) - 1 - 2 * (i:ℂ)) * (t * Complex.I))‖ := by
  set A : ℝ := (1 + k + |c|) / t + 1
  have hA : 0 < A := by positivity
  refine ⟨1 / (2 * A), by positivity, fun D hD y hy i hi => ?_⟩
  have hD' : (k:ℝ) + 1 ≤ D := by exact_mod_cast hD
  have key : ∀ u : ℂ, u.re = c - y.re → ((D:ℝ) - k) * t ≤ |u.im| → 1 / (2 * A) * (D + |y.re|) ≤ ‖phiR u‖ := fun u h1 h2 => by
    have h3 : |c - y.re| ≤ ‖u‖ := by rw [← h1]; exact Complex.abs_re_le_norm u
    have h4 : ((D:ℝ) - k) * t ≤ ‖u‖ := h2.trans (Complex.abs_im_le_norm u)
    have h5 : |y.re| ≤ |c - y.re| + |c| := by
      have := abs_sub_abs_le_abs_sub y.re c
      rw [abs_sub_comm y.re c] at this; linarith
    have h6 : ((D:ℝ) - k) ≤ ‖u‖ / t := by rwa [le_div_iff₀ ht]
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have h7 : (D:ℝ) + |y.re| ≤ A * ‖u‖ := by
      have h8 : (D:ℝ) + |c| ≤ (1 + k + |c|) * ((D:ℝ) - k) := by nlinarith [abs_nonneg c]
      have h9 : (1 + k + |c|) * ((D:ℝ) - k) ≤ (1 + k + |c|) * (‖u‖ / t) := mul_le_mul_of_nonneg_left h6 (by positivity)
      have e : A * ‖u‖ = (1 + k + |c|) * (‖u‖ / t) + ‖u‖ := by simp only [A]; ring
      rw [e]; linarith
    unfold phiR
    rw [norm_div, Complex.norm_two, one_div, inv_mul_le_iff₀ (by positivity)]
    linarith
  exact ⟨key _ (re_shift k D i c y).1 (im_shift ht D hi c hy).1, key _ (re_shift k D i c y).2 (im_shift ht D hi c hy).2⟩

theorem abs_sinh_im_le (z : ℂ) : |Real.sinh z.im| ≤ ‖Complex.sin z‖ := by
  have e1 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by rw [Complex.norm_exp]; simp
  have e2 : ‖Complex.exp (-z * Complex.I)‖ = Real.exp z.im := by rw [Complex.norm_exp]; simp
  unfold Complex.sin
  rw [norm_div, Complex.norm_two, norm_mul, Complex.norm_I, mul_one, Real.sinh_eq]
  have := abs_norm_sub_norm_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))
  rw [e1, e2] at this
  rw [abs_div, abs_two]
  linarith

/-- On the circle every factor of (3.23) is at least c' e^{Dt/2} for D ≥ d. -/
theorem low_T {t : ℝ} (ht : 0 < t) (k : ℕ) (c : ℝ) : ∃ c' : ℝ, 0 < c' ∧ ∀ D : ℕ, k + 1 ≤ D → ∀ y : ℂ, |y.im| ≤ t → ∀ i < k,
    c' * Real.exp (D * t / 2) ≤ ‖phiT (c - y + D * (t * Complex.I) + ((k:ℂ) - 1 - 2 * (i:ℂ)) * (t * Complex.I))‖ ∧
    c' * Real.exp (D * t / 2) ≤ ‖phiT (c - y - D * (t * Complex.I) + ((k:ℂ) - 1 - 2 * (i:ℂ)) * (t * Complex.I))‖ := by
  have h0 : Real.exp (-t) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  refine ⟨Real.exp (-(k * t / 2)) * (1 - Real.exp (-t)) / 2, by have := Real.exp_pos (-(k * t / 2)); nlinarith,
    fun D hD y hy i hi => ?_⟩
  have hD' : (k:ℝ) + 1 ≤ D := by exact_mod_cast hD
  have key : ∀ u : ℂ, ((D:ℝ) - k) * t ≤ |u.im| →
      Real.exp (-(k * t / 2)) * (1 - Real.exp (-t)) / 2 * Real.exp (D * t / 2) ≤ ‖phiT u‖ := fun u h1 => by
    have h2 := abs_sinh_im_le (u/2)
    have e : (u/2).im = u.im / 2 := by simp
    rw [e, Real.abs_sinh] at h2
    refine le_trans ?_ h2
    have h3 : ((D:ℝ) - k) * t / 2 ≤ |u.im / 2| := by rw [abs_div, abs_two]; linarith
    refine le_trans ?_ (Real.sinh_le_sinh.2 h3)
    rw [Real.sinh_eq]
    have e1 : Real.exp (((D:ℝ) - k) * t / 2) = Real.exp (-(k * t / 2)) * Real.exp (D * t / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have h4 : Real.exp (-(((D:ℝ) - k) * t / 2)) ≤ Real.exp (((D:ℝ) - k) * t / 2) * Real.exp (-t) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    rw [e1] at h4 ⊢
    nlinarith
  exact ⟨key _ (im_shift ht D hi c hy).1, key _ (im_shift ht D hi c hy).2⟩

theorem common {g : ι → ℝ} (h : ∀ ν, 0 < g ν) : ∃ c' : ℝ, 0 < c' ∧ ∀ ν, c' ≤ g ν := by
  have h1 : ∀ᶠ c' in 𝓝[>] (0:ℝ), ∀ ν, c' ≤ g ν :=
    Filter.eventually_all.2 fun ν => mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (h ν))
  obtain ⟨c', h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨c', h3, h2⟩

/-- **The lower bound of (3.23) on the line** (07_thermal.tex:22-27): |𝒯_D(x; 0)| ≥ χ_D (c' U_D)^n for |Im x| ≤ t and all D ≥ d,
with U_D = D + |Re x| and n = 2 Σ (d - 1). -/
theorem vacuum_lower_isotropic {t : ℝ} (ht : 0 < t) (z : ℝ) (k : ι → ℕ) (c : ι → ℝ) : ∃ c' : ℝ, 0 < c' ∧
    ∀ D : ℕ, 1 ≤ D → (∀ ν, k ν + 1 ≤ D) → ∀ y : ℂ, |y.im| ≤ t → chi z D * (c' * (D + |y.re|)) ^ (2 * ∑ ν, k ν) ≤
      ‖(chi z D : ℂ) * ∏ ν, Qs phiR (t * Complex.I) (k ν) (c ν - y + D * (t * Complex.I)) *
        Qs phiR (t * Complex.I) (k ν) (c ν - y - D * (t * Complex.I))‖ := by
  choose g hg h using fun ν => low_R ht (k ν) (c ν)
  obtain ⟨c', hc, hle⟩ := common hg
  refine ⟨c', hc, fun D hD1 hD y hy => ?_⟩
  have hw : (0:ℝ) ≤ D + |y.re| := by positivity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (chi_pos z hD1).le]
  refine mul_le_mul_of_nonneg_left (vac_lower (by positivity) fun ν i hi => ?_) (chi_pos z hD1).le
  have h1 := h ν D (hD ν) y hy i hi
  have h2 := mul_le_mul_of_nonneg_right (hle ν) hw
  exact ⟨h2.trans h1.1, h2.trans h1.2⟩

/-- **The lower bound of (3.23) on the circle** (07_thermal.tex:22-27), with U_D = e^{Dt/2}. -/
theorem vacuum_lower_easyAxis {t : ℝ} (ht : 0 < t) (z : ℝ) (k : ι → ℕ) (c : ι → ℝ) : ∃ c' : ℝ, 0 < c' ∧
    ∀ D : ℕ, 1 ≤ D → (∀ ν, k ν + 1 ≤ D) → ∀ y : ℂ, |y.im| ≤ t → chi z D * (c' * Real.exp (D * t / 2)) ^ (2 * ∑ ν, k ν) ≤
      ‖(chi z D : ℂ) * ∏ ν, Qs phiT (t * Complex.I) (k ν) (c ν - y + D * (t * Complex.I)) *
        Qs phiT (t * Complex.I) (k ν) (c ν - y - D * (t * Complex.I))‖ := by
  choose g hg h using fun ν => low_T ht (k ν) (c ν)
  obtain ⟨c', hc, hle⟩ := common hg
  refine ⟨c', hc, fun D hD1 hD y hy => ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (chi_pos z hD1).le]
  refine mul_le_mul_of_nonneg_left (vac_lower (by positivity) fun ν i hi => ?_) (chi_pos z hD1).le
  have h1 := h ν D (hD ν) y hy i hi
  have h2 := mul_le_mul_of_nonneg_right (hle ν) (Real.exp_pos (D * t / 2)).le
  exact ⟨h2.trans h1.1, h2.trans h1.2⟩

/-! ### Taylor coefficients of the scalar factors -/

/-- R_j and B_j of one pair are holomorphic in λ and at most one in modulus on one disc, uniformly in the row and the rapidity. -/
theorem scalar_disc {t : ℝ} (ht : 0 < t) (hs : Small ϕ t) (hd : Differentiable ℂ ϕ) (hz : ∀ u : ℂ, u.im ≠ 0 → ϕ u ≠ 0)
    (k : ℕ) : ∃ r : ℝ, 0 < r ∧ ∀ (j : ℕ) (x : ℝ),
      (DifferentiableOn ℂ (Rj ϕ (t * Complex.I) j k x) (Metric.ball 0 r) ∧
        ∀ lam ∈ Metric.ball (0:ℂ) r, ‖Rj ϕ (t * Complex.I) j k x lam‖ ≤ 1) ∧
      (DifferentiableOn ℂ (Bj ϕ (t * Complex.I) j k x) (Metric.ball 0 r) ∧
        ∀ lam ∈ Metric.ball (0:ℂ) r, ‖Bj ϕ (t * Complex.I) j k x lam‖ ≤ 1) := by
  have h1 := fac_small ht hs k one_pos
  have hc : Continuous fun l : ℂ => |l.im| := by fun_prop
  have h2 : ∀ᶠ l in 𝓝 (0:ℂ), |l.im| < 2 * t := (hc.tendsto 0).eventually (gt_mem_nhds (by simpa using ht))
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  have hπ : (1:ℝ) < π := by linarith [Real.pi_gt_three]
  refine ⟨r, hr, fun j x => ?_⟩
  have d1 : ∀ lam ∈ Metric.ball (0:ℂ) r, DifferentiableAt ℂ (facR ϕ (t * Complex.I) j k x) lam := fun lam hl =>
    (den_diff hd j k x lam).inv (den_ne hz j k x (h lam hl).2)
  have d2 : ∀ lam ∈ Metric.ball (0:ℂ) r, DifferentiableAt ℂ (facB ϕ (t * Complex.I) j k x) lam := fun lam hl =>
    (num_diff hd j k x lam).mul (d1 lam hl)
  refine ⟨⟨fun lam hl => ?_, fun lam hl => ((h lam hl).1 j x).1.log_le hπ⟩,
    ⟨fun lam hl => ?_, fun lam hl => ((h lam hl).1 j x).2.log_le hπ⟩⟩
  · exact (((d1 lam hl).div_const _).clog (((h lam hl).1 j x).1.slit le_rfl)).differentiableWithinAt
  · exact (((d2 lam hl).div_const _).clog (((h lam hl).1 j x).2.slit le_rfl)).differentiableWithinAt

/-- **The Taylor coefficients of R_j and B_j are bounded uniformly in the row and in the rapidity** (07_thermal.tex:77-81):
|∂_λ^n R_j(0)|/n! ≤ C^n and |∂_λ^n B_j(0)|/n! ≤ C^n for every n, with C depending only on the dimension of the pair. -/
theorem scalar_taylor {t : ℝ} (ht : 0 < t) (hs : Small ϕ t) (hd : Differentiable ℂ ϕ) (hz : ∀ u : ℂ, u.im ≠ 0 → ϕ u ≠ 0)
    (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (n j : ℕ) (x : ℝ), ‖iteratedDeriv n (Rj ϕ (t * Complex.I) j k x) 0‖ / n ! ≤ C ^ n ∧
      ‖iteratedDeriv n (Bj ϕ (t * Complex.I) j k x) 0‖ / n ! ≤ C ^ n := by
  obtain ⟨r, hr, h⟩ := scalar_disc ht hs hd hz k
  have hr2 : 0 < r / 2 := half_pos hr
  have hsub : Metric.closedBall (0:ℂ) (r/2) ⊆ Metric.ball 0 r := Metric.closedBall_subset_ball (half_lt_self hr)
  have key : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f (Metric.ball 0 r) → (∀ lam ∈ Metric.ball (0:ℂ) r, ‖f lam‖ ≤ 1) → ∀ n : ℕ,
      ‖iteratedDeriv n f 0‖ / n ! ≤ (2 / r) ^ n := fun {f} hf hb n => by
    have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr2
      ((hf.mono (by rw [closure_ball _ hr2.ne']; exact hsub)).diffContOnCl)
      fun lam hl => hb lam (hsub (Metric.sphere_subset_closedBall hl))
    rw [div_le_iff₀ (by positivity)]
    refine h1.trans_eq ?_
    rw [mul_one, div_eq_mul_inv, mul_comm, ← inv_pow, inv_div]
  exact ⟨2 / r, by positivity, fun n j x => ⟨key (h j x).1.1 (h j x).1.2 n, key (h j x).2.1 (h j x).2.2 n⟩⟩

/-- The uniform bound of the Taylor coefficients at Δ = 1. -/
theorem scalar_taylor_isotropic (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (n j : ℕ) (x : ℝ),
    ‖iteratedDeriv n (Rj phiR Complex.I j k x) 0‖ / n ! ≤ C ^ n ∧
      ‖iteratedDeriv n (Bj phiR Complex.I j k x) 0‖ / n ! ≤ C ^ n := by
  have h := scalar_taylor one_pos (small_R one_pos) phiR_diff phiR_im k
  rwa [show ((1:ℝ):ℂ) * Complex.I = Complex.I by simp] at h

/-- The uniform bound of the Taylor coefficients for Δ > 1, η = it and t = arcosh Δ. -/
theorem scalar_taylor_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (n j : ℕ) (x : ℝ),
    ‖iteratedDeriv n (Rj phiT (Real.arcosh Δ * Complex.I) j k x) 0‖ / n ! ≤ C ^ n ∧
      ‖iteratedDeriv n (Bj phiT (Real.arcosh Δ * Complex.I) j k x) 0‖ / n ! ≤ C ^ n :=
  scalar_taylor (Real.arcosh_pos hΔ) (small_T (Real.arcosh_pos hΔ)) phiT_diff phiT_im k

#print axioms vacuum_lower_isotropic
#print axioms vacuum_lower_easyAxis
#print axioms scalar_taylor_isotropic
#print axioms scalar_taylor_easyAxis
end XXZ.AnnalsGibbs.TBA.Column
end
