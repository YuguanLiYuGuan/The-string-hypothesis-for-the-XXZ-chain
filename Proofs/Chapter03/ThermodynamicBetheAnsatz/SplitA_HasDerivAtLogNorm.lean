import AnnalsGibbs.ClaudeTBAPsiD
import AnnalsGibbs.ClaudeTBACauchy
import Mathlib.Analysis.Complex.Tietze
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
Separation of the logarithmic derivatives (04_inversion.tex:285-376), general part.

The functions A = F_{0D} and B = F_{1,D+1} depend on the length L and on the sample ω, and are holomorphic on an open set U.  Let
p = AB/(h_0h_D).

* `MeanZero.prob`: if the means E_L|g_{L,ω}(ζ)| of holomorphic functions tend to zero uniformly on compact sets, then g_{L,ω}
  tends to zero in probability, uniformly on compact sets.  This is the submean inequality on discs with Tonelli and Markov.
* `split_core`: (3.14) for one pair A, B.  Let h_0h_D = cG^n with c and G holomorphic and without zeros on U.  If p is close to 1
  and p((B'/B - A'/A)/2n - d) is close to 0 near a compact set K, then A and B have no zeros on K, and A'/(nA), B'/(nB) are close
  to G'/(2G) ∓ d there.
* `int_core`: (3.15) for one pair A, B with |A| = |B| on the midline, by integration of (3.14) along vertical segments.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Inv
open Seg InnerProductSpace

/-! ### From means to uniform bounds -/

/-- The submean inequality on a disc: πr²|g(c)| ≤ ∫_{|w-c|≤r} |g|. -/
theorem submean {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hc : closedBall c r ⊆ U) : ENNReal.ofReal (π * r^2) * ‖g c‖ₑ ≤ ∫⁻ w in closedBall c r, ‖g w‖ₑ := by
  obtain ⟨u, hu, h1⟩ := Complex.exists_norm_mul_eq_self (g c)
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  have h2 : u⁻¹ * g c = ‖g c‖ := by conv_lhs => rw [← h1]
                                    rw [inv_mul_cancel_left₀ hu0]
  have hh : HarmonicOnNhd (fun w => (u⁻¹ * g w).re) (closedBall c r) := fun w hw =>
    (analyticAt_const.mul (hg.analyticAt (hU.mem_nhds (hc hw)))).harmonicAt_re
  have h3 := Har.area_mean hr hh
  rw [h2, Complex.ofReal_re] at h3
  have h4 : ENNReal.ofReal (π * r^2) * ‖g c‖ₑ = ‖∫ w in closedBall c r, (u⁻¹ * g w).re‖ₑ := by
    rw [h3, eNorm_mul, Real.eNorm_of_nonneg (by positivity), Real.eNorm_of_nonneg (norm_nonneg _), ofReal_norm]
  rw [h4]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun w => ?_)
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((Complex.abs_re_le_norm _).trans_eq ?_)
  rw [norm_mul, norm_inv, hu, inv_one, one_mul]

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))

/-- The functions g_{L,ω} tend to zero in probability, uniformly on compact subsets of U. -/
def ProbZero (U : Set ℂ) (g : ∀ L, Ω L → ℂ → ℂ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ U → ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ∃ ζ ∈ K, ε ≤ ‖g L ω ζ‖}) atTop (𝓝 0)

/-- The means E_L|g_{L,ω}(ζ)| tend to zero, uniformly for ζ in compact subsets of U. -/
def MeanZero (U : Set ℂ) (g : ∀ L, Ω L → ℂ → ℂ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ U → Tendsto (fun L => ⨆ ζ ∈ K, ∫⁻ ω, ‖g L ω ζ‖ₑ ∂P L) atTop (𝓝 0)

variable {P}

/-- Finitely many exceptional events. -/
theorem prob_union {A B C : ∀ L, Set (Ω L)} (hA : Tendsto (fun L => P L (A L)) atTop (𝓝 0))
    (hB : Tendsto (fun L => P L (B L)) atTop (𝓝 0)) (h : ∀ᶠ L in atTop, C L ⊆ A L ∪ B L) :
    Tendsto (fun L => P L (C L)) atTop (𝓝 0) := by
  have h3 := hA.add hB
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 (Eventually.of_forall fun L => zero_le) ?_
  filter_upwards [h] with L hL
  exact (measure_mono hL).trans (measure_union_le _ _)

theorem prob_mono {A C : ∀ L, Set (Ω L)} (hA : Tendsto (fun L => P L (A L)) atTop (𝓝 0)) (h : ∀ᶠ L in atTop, C L ⊆ A L) :
    Tendsto (fun L => P L (C L)) atTop (𝓝 0) :=
  prob_union hA hA (h.mono fun _ hL => hL.trans subset_union_left)

theorem ProbZero.mono {U V : Set ℂ} {g : ∀ L, Ω L → ℂ → ℂ} (h : ProbZero P U g) (hV : V ⊆ U) : ProbZero P V g :=
  fun K hK hKV => h K hK (hKV.trans hV)

/-- Convergence of the means implies uniform convergence in probability on compact sets, for holomorphic functions. -/
theorem MeanZero.prob [∀ L, DiscreteMeasurableSpace (Ω L)] [∀ L, IsProbabilityMeasure (P L)] {U : Set ℂ} (hU : IsOpen U)
    {g : ∀ L, Ω L → ℂ → ℂ} (hg : ∀ L ω, DifferentiableOn ℂ (g L ω) U) (h : MeanZero P U g) : ProbZero P U g := by
  intro K hK hKU ε hε
  refine hK.induction_on (p := fun S => Tendsto (fun L => P L {ω | ∃ ζ ∈ S, ε ≤ ‖g L ω ζ‖}) atTop (𝓝 0)) ?_ ?_ ?_ ?_
  · simp
  · exact fun S T hST hT => prob_mono hT (Eventually.of_forall fun L ω ⟨ζ, h1, h2⟩ => ⟨ζ, hST h1, h2⟩)
  · exact fun S T hS hT => prob_union hS hT (Eventually.of_forall fun L ω ⟨ζ, h1, h2⟩ =>
      h1.elim (fun h1 => .inl ⟨ζ, h1, h2⟩) fun h1 => .inr ⟨ζ, h1, h2⟩)
  intro c hc
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU c (hKU hc)
  set ρ := r / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  set B := closedBall c (2 * ρ) with hB
  have hBU : B ⊆ U := (closedBall_subset_ball (by rw [hρ]; linarith)).trans hrU
  have hBc : IsCompact B := isCompact_closedBall c _
  refine ⟨ball c ρ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds c hρ0), ?_⟩
  -- the area mean
  let m : ∀ L, Ω L → ℝ≥0∞ := fun L ω => ∫⁻ w in B, ‖g L ω w‖ₑ
  set a := ENNReal.ofReal (π * ρ^2) with ha
  have ha0 : a ≠ 0 := by rw [ha]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have ha1 : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have e0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
  have h1 : ∀ L, {ω | ∃ ζ ∈ ball c ρ, ε ≤ ‖g L ω ζ‖} ⊆ {ω | a * ENNReal.ofReal ε ≤ m L ω} := fun L ω ⟨ζ, h1, h2⟩ => by
    have h3 : closedBall ζ ρ ⊆ B := closedBall_subset_closedBall' (by linarith [mem_ball.1 h1])
    refine le_trans ?_ ((submean hU (hg L ω) hρ0 (h3.trans hBU)).trans (lintegral_mono_set h3))
    rw [← ofReal_norm]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal h2) _
  -- Tonelli
  have h2 : ∀ L, ∫⁻ ω, m L ω ∂P L ≤ (⨆ ζ ∈ B, ∫⁻ ω, ‖g L ω ζ‖ₑ ∂P L) * volume B := fun L => by
    choose G hG using fun ω : Ω L => ContinuousMap.exists_restrict_eq hBc.isClosed
      ⟨B.domRestrict (g L ω), continuousOn_iff_continuous_domRestrict.1 ((hg L ω).continuousOn.mono hBU)⟩
    have hG' : ∀ ω, ∀ w ∈ B, G ω w = g L ω w := fun ω w hw => congrFun (congrArg DFunLike.coe (hG ω)) ⟨w, hw⟩
    have m1 : Measurable (Function.uncurry fun (w : ℂ) (ω : Ω L) => ‖G ω w‖ₑ) :=
      measurable_uncurry_of_continuous_of_measurable (fun ω => (G ω).continuous.eNorm) fun _ => Measurable.of_discrete
    have e1 : ∀ ω, m L ω = ∫⁻ w in B, ‖G ω w‖ₑ := fun ω =>
      setLIntegral_congr_fun measurableSet_closedBall fun w hw => by beta_reduce; rw [hG' ω w hw]
    simp only [e1]
    rw [lintegral_lintegral_swap (f := fun (ω : Ω L) (w : ℂ) => ‖G ω w‖ₑ) (m1.comp measurable_swap).aemeasurable]
    rw [← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_closedBall fun w hw => ?_
    refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun ζ (_ : ζ ∈ B) => ∫⁻ ω, ‖g L ω ζ‖ₑ ∂P L) w hw)
    exact lintegral_congr fun ω => by rw [hG' ω w hw]
  -- Markov
  have h3 : ∀ L, P L {ω | ∃ ζ ∈ ball c ρ, ε ≤ ‖g L ω ζ‖} ≤
      (⨆ ζ ∈ B, ∫⁻ ω, ‖g L ω ζ‖ₑ ∂P L) * volume B / (a * ENNReal.ofReal ε) := fun L => by
    refine (measure_mono (h1 L)).trans ?_
    refine (meas_ge_le_lintegral_div (Measurable.of_discrete).aemeasurable (mul_ne_zero ha0 e0)
      (ENNReal.mul_ne_top ha1 ENNReal.ofReal_ne_top)).trans ?_
    exact ENNReal.div_le_div_right (h2 L) _
  have h4 := ENNReal.Tendsto.div_const (ENNReal.Tendsto.mul_const (h B hBc hBU) (.inr (hBc.measure_lt_top (μ := volume)).ne))
    (b := a * ENNReal.ofReal ε) (.inr (mul_ne_zero ha0 e0))
  rw [zero_mul, ENNReal.zero_div] at h4
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun L => zero_le) h3

/-! ### Separation of the logarithmic derivatives -/

/-- p = AB/(h_0h_D), for an arbitrary denominator. -/
def quot (H A B : ℂ → ℂ) (ζ : ℂ) : ℂ := A ζ * B ζ / H ζ

/-- p(B'/B - A'/A) = (AB' - A'B)/(h_0h_D), defined also at the zeros of A and B. -/
def wron (H A B : ℂ → ℂ) (ζ : ℂ) : ℂ := (A ζ * deriv B ζ - deriv A ζ * B ζ) / H ζ

theorem quot_ne {p : ℂ} (h : ‖p - 1‖ < 1/2) : 1/2 ≤ ‖p‖ ∧ ‖p‖ ≤ 2 := by
  have h1 := norm_sub_norm_le (1:ℂ) p
  have h2 := norm_sub_norm_le p 1
  rw [norm_one, norm_sub_rev] at h1
  rw [norm_one] at h2
  constructor <;> linarith

/-- The algebra of the separation: with q = p'/p = a + b - (s + ng) and e = p((b - a)/2n - d). -/
theorem sep_alg {p a b s g d n : ℂ} (hp : p ≠ 0) (hn : n ≠ 0) :
    b/n - (g/2 + d) = s/(2*n) + (p*(a + b - (s + n*g)))/(2*n*p) + (p*(b - a)/(2*n) - p*d)/p ∧
    a/n - (g/2 - d) = s/(2*n) + (p*(a + b - (s + n*g)))/(2*n*p) - (p*(b - a)/(2*n) - p*d)/p := by
  constructor <;> field_simp <;> ring

theorem sep_bound {p e q s n : ℂ} {δ ρ M ε : ℝ} (hp : 1/2 ≤ ‖p‖) (he : ‖e‖ ≤ δ) (hq : ‖q‖ ≤ δ/ρ) (hs : ‖s‖ ≤ M)
    (hδ : 0 < δ) (hρ : 0 < ρ) (hδε : δ ≤ ε/4) (hn : 1 ≤ ‖n‖ * ρ) (hn2 : 2 * M < ‖n‖ * ε) (hn0 : n ≠ 0) :
    ‖s/(2*n) + q/(2*n*p) + e/p‖ < ε ∧ ‖s/(2*n) + q/(2*n*p) - e/p‖ < ε := by
  have n0 : 0 < ‖n‖ := norm_pos_iff.2 hn0
  have p0 : 0 < ‖p‖ := by linarith
  have h1 : ‖s/(2*n)‖ < ε/4 := by
    rw [norm_div, norm_mul, Complex.norm_two, div_lt_iff₀ (by positivity)]; linarith
  have h2 : ‖q/(2*n*p)‖ ≤ δ := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_two, div_le_iff₀ (by positivity)]
    have h3 : δ/ρ ≤ δ * ‖n‖ := by rw [div_le_iff₀ hρ]; nlinarith
    have h4 : ‖n‖ ≤ 2 * ‖n‖ * ‖p‖ := by nlinarith
    calc ‖q‖ ≤ δ * ‖n‖ := hq.trans h3
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hδ.le
  have h3 : ‖e/p‖ ≤ 2 * δ := by
    rw [norm_div, div_le_iff₀ p0]; nlinarith
  constructor
  · calc _ ≤ ‖s/(2*n)‖ + ‖q/(2*n*p)‖ + ‖e/p‖ := norm_add₃_le
      _ < ε := by linarith
  · calc _ ≤ ‖s/(2*n) + q/(2*n*p)‖ + ‖e/p‖ := norm_sub_le _ _
      _ ≤ ‖s/(2*n)‖ + ‖q/(2*n*p)‖ + ‖e/p‖ := by gcongr; exact norm_add_le _ _
      _ < ε := by linarith

section Core
variable {U : Set ℂ} {c G d : ℂ → ℂ}

/-- p' = p(A'/A + B'/B - H'/H) for H = cG^n. -/
theorem quot_deriv (hU : IsOpen U) (hc : DifferentiableOn ℂ c U) (hc0 : ∀ ζ ∈ U, c ζ ≠ 0) (hG : DifferentiableOn ℂ G U)
    (hG0 : ∀ ζ ∈ U, G ζ ≠ 0) (n : ℕ) {A B : ℂ → ℂ} (hA : DifferentiableOn ℂ A U) (hB : DifferentiableOn ℂ B U)
    {ζ : ℂ} (hζ : ζ ∈ U) (a0 : A ζ ≠ 0) (b0 : B ζ ≠ 0) : deriv (quot (fun ζ => c ζ * G ζ ^ n) A B) ζ =
      quot (fun ζ => c ζ * G ζ ^ n) A B ζ * (logDeriv A ζ + logDeriv B ζ - (logDeriv c ζ + n * logDeriv G ζ)) := by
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

/-- (3.14) for one pair A, B: if p = AB/(cG^n) is close to 1 and p((B'/B - A'/A)/2n - d) is close to 0 on a neighbourhood of K,
then A and B have no zeros on K, and A'/(nA) and B'/(nB) are close to G'/(2G) ∓ d there, for all large n. -/
theorem split_core (hU : IsOpen U) (hc : DifferentiableOn ℂ c U) (hc0 : ∀ ζ ∈ U, c ζ ≠ 0) (hG : DifferentiableOn ℂ G U)
    (hG0 : ∀ ζ ∈ U, G ζ ≠ 0) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∃ n₀ : ℕ, 0 < n₀ ∧ ∃ K' : Set ℂ, IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ U ∧ ∀ n : ℕ, n₀ ≤ n → ∀ A B : ℂ → ℂ,
      DifferentiableOn ℂ A U → DifferentiableOn ℂ B U → (∀ ζ ∈ K', ‖quot (fun ζ => c ζ * G ζ ^ n) A B ζ - 1‖ < δ) →
      (∀ ζ ∈ K', ‖wron (fun ζ => c ζ * G ζ ^ n) A B ζ / (2 * (n:ℂ)) - quot (fun ζ => c ζ * G ζ ^ n) A B ζ * d ζ‖ < δ) →
      ∀ ζ ∈ K, A ζ ≠ 0 ∧ B ζ ≠ 0 ∧ ‖logDeriv B ζ / n - (logDeriv G ζ / 2 + d ζ)‖ < ε ∧
        ‖logDeriv A ζ / n - (logDeriv G ζ / 2 - d ζ)‖ < ε := by
  obtain ⟨ρ, hρ, hρU⟩ := hK.exists_cthickening_subset_open hU hKU
  have h1 : ContinuousOn (logDeriv c) K := by
    have h2 : ContinuousOn (fun ζ => deriv c ζ / c ζ) U := ((hc.deriv hU).continuousOn).div hc.continuousOn hc0
    exact h2.mono hKU
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn h1
  obtain ⟨m, hm⟩ := exists_nat_gt (max (1/ρ) (2*M/ε))
  have hm1 : 1/ρ < m := (le_max_left _ _).trans_lt hm
  have hm2 : 2*M/ε < m := (le_max_right _ _).trans_lt hm
  have hm0 : (0:ℝ) < m := (by positivity : 0 < 1/ρ).trans hm1
  refine ⟨min (1/2) (ε/4), by positivity, min_le_left _ _, m, by exact_mod_cast hm0, cthickening ρ K, hK.cthickening,
    self_subset_cthickening K, hρU, fun n hn A B hA hB hp hw ζ hζ => ?_⟩
  set δ := min (1/2) (ε/4) with hδ
  have hδ0 : 0 < δ := by positivity
  have hnm : (m:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := hm0.trans_le hnm
  have hn1 : (n:ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hζ' : ζ ∈ cthickening ρ K := self_subset_cthickening K hζ
  have hζU := hKU hζ
  have p1 := quot_ne ((hp ζ hζ').trans_le (min_le_left _ _))
  have p0 : quot (fun ζ => c ζ * G ζ ^ n) A B ζ ≠ 0 := norm_pos_iff.1 (by linarith [p1.1])
  have ab : A ζ * B ζ ≠ 0 := fun h => p0 (by unfold quot; rw [h, zero_div])
  have a0 := left_ne_zero_of_mul ab
  have b0 := right_ne_zero_of_mul ab
  -- Cauchy's estimate
  have hH : DifferentiableOn ℂ (quot (fun ζ => c ζ * G ζ ^ n) A B) U :=
    (hA.mul hB).div (hc.mul (hG.pow n)) fun z hz => mul_ne_zero (hc0 z hz) (pow_ne_zero n (hG0 z hz))
  have hb : closedBall ζ ρ ⊆ cthickening ρ K := closedBall_subset_cthickening hζ ρ
  have h2 : ‖deriv (quot (fun ζ => c ζ * G ζ ^ n) A B) ζ‖ ≤ δ/ρ := by
    have h3 : deriv (fun z => quot (fun ζ => c ζ * G ζ ^ n) A B z - 1) ζ = deriv (quot (fun ζ => c ζ * G ζ ^ n) A B) ζ :=
      deriv_sub_const _
    rw [← h3]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ ?_ fun z hz => (hp z (hb (sphere_subset_closedBall hz))).le
    refine DifferentiableOn.diffContOnCl fun z hz => ?_
    rw [closure_ball ζ hρ.ne'] at hz
    exact ((hH.sub_const 1).differentiableAt (hU.mem_nhds (hρU (hb hz)))).differentiableWithinAt
  rw [quot_deriv hU hc hc0 hG hG0 n hA hB hζU a0 b0] at h2
  -- the difference of the derivatives
  have h4 : wron (fun ζ => c ζ * G ζ ^ n) A B ζ =
      quot (fun ζ => c ζ * G ζ ^ n) A B ζ * (logDeriv B ζ - logDeriv A ζ) := by
    unfold wron quot
    rw [logDeriv_apply, logDeriv_apply]
    field_simp
  have h5 := hw ζ hζ'
  rw [h4] at h5
  have hnn : ‖(n:ℂ)‖ = n := by simp
  obtain ⟨e1, e2⟩ := sep_alg (a := logDeriv A ζ) (b := logDeriv B ζ) (s := logDeriv c ζ) (g := logDeriv G ζ) (d := d ζ) p0 hn1
  obtain ⟨f1, f2⟩ := sep_bound (n := (n:ℂ)) (ε := ε) (M := M) p1.1 h5.le h2 (hM ζ hζ) hδ0 hρ (min_le_right _ _)
    (by rw [hnn]; rw [div_lt_iff₀ hρ] at hm1; nlinarith) (by rw [hnn]; rw [div_lt_iff₀ hε] at hm2; nlinarith) hn1
  exact ⟨a0, b0, by rw [e1]; exact f1, by rw [e2]; exact f2⟩

end Core

/-! ### Integration along vertical segments -/

/-- The derivative of log|g| along a curve is Re(g'/g). -/
theorem hasDerivAt_log_norm {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (hg : HasDerivAt g g' t) (h0 : g t ≠ 0) :
    HasDerivAt (fun s => Real.log ‖g s‖) (g' / g t).re t := by
  have h1 := hg.norm_sq
  have h2 : 0 < ‖g t‖ := norm_pos_iff.2 h0
  have h3 := (h1.log (by positivity)).const_mul (1/2)
  have e1 : (fun s => 1/2 * Real.log (‖g s‖^2)) = fun s => Real.log ‖g s‖ := by
    funext s; rw [Real.log_pow]; push_cast; ring
  rw [e1] at h3
  convert h3 using 1
  rw [Complex.inner, Complex.div_re, Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  field_simp
  ring

/-- ∂_y log|f| = -Im(f'/f). -/
theorem log_vertical {f : ℂ → ℂ} {x y : ℝ} (hf : DifferentiableAt ℂ f (x + y * Complex.I)) (h0 : f (x + y * Complex.I) ≠ 0) :
    HasDerivAt (fun h : ℝ => Real.log ‖f (x + h * Complex.I)‖) (-(logDeriv f (x + y * Complex.I)).im) y := by
  have h1 : HasDerivAt (fun h : ℝ => f (x + h * Complex.I)) (deriv f (x + y * Complex.I) * Complex.I) y :=
    HasDerivAt.comp (h₂ := f) (h := fun h : ℝ => (x:ℂ) + (h:ℂ) * Complex.I) y hf.hasDerivAt (Smooth.hasDerivAt_vert x y)
  have h2 := hasDerivAt_log_norm h1 h0
  rwa [show ∀ a b : ℂ, a * Complex.I / b = a / b * Complex.I from fun a b => by ring, Complex.mul_I_re, ← logDeriv_apply] at h2

/-- ∂_x log|f| = Re(f'/f) on the real axis. -/
theorem log_horizontal {f : ℂ → ℂ} {x : ℝ} (hf : DifferentiableAt ℂ f x) (h0 : f x ≠ 0) :
    HasDerivAt (fun h : ℝ => Real.log ‖f h‖) (logDeriv f x).re x := by
  have h1 : HasDerivAt (fun h : ℝ => f h) (deriv f x * 1) x :=
    HasDerivAt.comp (h₂ := f) (h := fun h : ℝ => (h:ℂ)) x hf.hasDerivAt (Smooth.hasDerivAt_horiz x)
  have h2 := hasDerivAt_log_norm h1 h0
  rwa [mul_one, ← logDeriv_apply] at h2

/-- The set U contains with ζ = x + iy the vertical segment from x to ζ. -/
def VertStar (U : Set ℂ) : Prop := ∀ ζ ∈ U, ∀ θ ∈ Icc (0:ℝ) 1, (ζ.re : ℂ) + ((θ * ζ.im : ℝ) : ℂ) * Complex.I ∈ U

theorem VertStar.real {U : Set ℂ} (h : VertStar U) {ζ : ℂ} (hζ : ζ ∈ U) : (ζ.re : ℂ) ∈ U := by
  simpa using h ζ hζ 0 ⟨le_rfl, zero_le_one⟩

theorem log_two_bound {p : ℝ} (h1 : 1/2 ≤ p) (h2 : p ≤ 2) : |Real.log p| ≤ Real.log 2 := by
  have h3 : Real.log (1/2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [abs_le]
  exact ⟨by rw [← h3]; exact Real.log_le_log (by norm_num) h1, Real.log_le_log (by linarith) h2⟩

section Vertical
variable {U : Set ℂ} {c G d : ℂ → ℂ} {J : ℂ → ℝ}

/-- (3.15) for one pair A, B with |A| = |B| on the midline: integration of (3.14) along the vertical segments, where J vanishes
on the midline and ∂_y J = Im d. -/
theorem int_core (hU : IsOpen U) (hUs : VertStar U) (hc : DifferentiableOn ℂ c U) (hc0 : ∀ ζ ∈ U, c ζ ≠ 0)
    (hG : DifferentiableOn ℂ G U) (hG0 : ∀ ζ ∈ U, G ζ ≠ 0) (J0 : ∀ x : ℝ, (x:ℂ) ∈ U → J x = 0)
    (hJ : ∀ ζ ∈ U, HasDerivAt (fun h : ℝ => J (ζ.re + h * Complex.I)) (d ζ).im ζ.im)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, 0 < n₀ ∧ ∃ K' : Set ℂ, IsCompact K' ∧ K' ⊆ U ∧ ∀ n : ℕ, n₀ ≤ n → ∀ A B : ℂ → ℂ,
      DifferentiableOn ℂ A U → DifferentiableOn ℂ B U → (∀ x : ℝ, (x:ℂ) ∈ U → ‖A x‖ = ‖B x‖) →
      (∀ ζ ∈ K', ‖quot (fun ζ => c ζ * G ζ ^ n) A B ζ - 1‖ < δ) →
      (∀ ζ ∈ K', ‖wron (fun ζ => c ζ * G ζ ^ n) A B ζ / (2 * (n:ℂ)) - quot (fun ζ => c ζ * G ζ ^ n) A B ζ * d ζ‖ < δ) →
      ∀ ζ ∈ K, (A ζ ≠ 0 ∧ |lg n (A ζ) - (Real.log ‖G ζ‖ / 2 + J ζ)| < ε) ∧
        B ζ ≠ 0 ∧ |lg n (B ζ) - (Real.log ‖G ζ‖ / 2 - J ζ)| < ε := by
  -- the segments from the midline to K
  let γ : ℂ × ℝ → ℂ := fun q => (q.1.re : ℂ) + ((q.2 * q.1.im : ℝ) : ℂ) * Complex.I
  have hγ : Continuous γ := by fun_prop
  set K₁ := γ '' (K ×ˢ Icc (0:ℝ) 1) with hK₁
  have K₁c : IsCompact K₁ := (hK.prod isCompact_Icc).image hγ
  have K₁U : K₁ ⊆ U := by
    rintro _ ⟨⟨ζ, θ⟩, ⟨h1, h2⟩, rfl⟩; exact hUs ζ (hKU h1) θ h2
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn (f := fun ζ : ℂ => ζ.im) Complex.continuous_im.continuousOn
  set M := max M₀ 0 with hMdef
  have hM : ∀ ζ ∈ K, |ζ.im| ≤ M := fun ζ hζ => (hM₀ ζ hζ).trans (le_max_left _ _)
  have M0 : 0 ≤ M := le_max_right _ _
  set ε₁ := ε / (2 * (M + 1)) with hε₁
  have ε₁0 : 0 < ε₁ := by positivity
  have hεM : ε₁ * M ≤ ε/2 := by
    rw [hε₁, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨δ, hδ, hδ2, n₁, hn₁, K₂, K₂c, K₁₂, K₂U, H⟩ := split_core (d := d) hU hc hc0 hG hG0 K₁c K₁U ε₁0
  have hlc : ContinuousOn (fun ζ => Real.log ‖c ζ‖) K₁ :=
    (((hc.continuousOn).norm).log fun z hz => norm_ne_zero_iff.2 (hc0 z hz)).mono K₁U
  obtain ⟨C, hC⟩ := K₁c.exists_bound_of_continuousOn hlc
  obtain ⟨m, hm⟩ := exists_nat_gt ((Real.log 2 + C)/ε)
  refine ⟨δ, hδ, max n₁ m, lt_max_of_lt_left hn₁, K₂, K₂c, K₂U, fun n hn A B hA hB hAB hp hw ζ hζ => ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hnm : (m:ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have n0 : (0:ℝ) < n := by exact_mod_cast hn₁.trans_le hn1
  have hs := H n hn1 A B hA hB hp hw
  set x := ζ.re with hx
  set y := ζ.im with hy
  have hζe : ζ = x + y * Complex.I := (Complex.re_add_im ζ).symm
  have seg : ∀ h ∈ uIcc 0 y, (x : ℂ) + h * Complex.I ∈ K₁ := fun h hh => by
    rw [← segment_eq_uIcc, segment_eq_image'] at hh
    obtain ⟨θ, hθ, rfl⟩ := hh
    exact ⟨(ζ, θ), ⟨hζ, hθ⟩, by simp [γ, hx, hy]⟩
  -- the values on the midline
  have hx1 : (x:ℂ) ∈ K₁ := by simpa using seg 0 left_mem_uIcc
  have mid : |Real.log ‖A x‖ - n * (Real.log ‖G x‖ / 2)| ≤ (Real.log 2 + C)/2 ∧
      |Real.log ‖B x‖ - n * (Real.log ‖G x‖ / 2)| ≤ (Real.log 2 + C)/2 := by
    obtain ⟨a0, b0, -, -⟩ := hs x hx1
    have hxU := K₁U hx1
    have q1 := quot_ne ((hp x (K₁₂ hx1)).trans_le hδ2)
    have e1 : Real.log ‖A x‖ + Real.log ‖B x‖ =
        Real.log ‖quot (fun ζ => c ζ * G ζ ^ n) A B x‖ + Real.log ‖c x‖ + n * Real.log ‖G x‖ := by
      have hc1 := norm_ne_zero_iff.2 (hc0 x hxU)
      have hG1 := norm_ne_zero_iff.2 (hG0 x hxU)
      have ha := norm_ne_zero_iff.2 a0
      have hb := norm_ne_zero_iff.2 b0
      unfold quot
      rw [norm_div, norm_mul, norm_mul, norm_pow, Real.log_div (mul_ne_zero ha hb) (mul_ne_zero hc1 (pow_ne_zero n hG1)),
        Real.log_mul ha hb, Real.log_mul hc1 (pow_ne_zero n hG1), Real.log_pow]
      ring
    have e2 := hAB x hxU
    have h1 := log_two_bound q1.1 q1.2
    have h2 := hC x hx1
    rw [Real.norm_eq_abs] at h2
    have h3 := abs_add_le (Real.log ‖quot (fun ζ => c ζ * G ζ ^ n) A B x‖) (Real.log ‖c x‖)
    rw [e2] at e1
    rw [e2]
    have e3 : Real.log ‖B x‖ - n * (Real.log ‖G x‖ / 2) =
        (Real.log ‖quot (fun ζ => c ζ * G ζ ^ n) A B x‖ + Real.log ‖c x‖)/2 := by linarith
    have h4 : |Real.log ‖B x‖ - n * (Real.log ‖G x‖ / 2)| ≤ (Real.log 2 + C)/2 := by
      rw [e3, abs_div, abs_two]; linarith
    exact ⟨h4, h4⟩
  have mid2 : (Real.log 2 + C)/2/n < ε/2 := by
    rw [div_lt_iff₀ n0]
    rw [div_lt_iff₀ hε] at hm
    nlinarith
  -- the mean value inequality
  have key : ∀ (F : ℂ → ℂ) (σ : ℝ), DifferentiableOn ℂ F U → (∀ z ∈ K₁, F z ≠ 0) →
      (∀ z ∈ K₁, ‖logDeriv F z / n - (logDeriv G z / 2 + σ * d z)‖ < ε₁) →
      |Real.log ‖F x‖ - n * (Real.log ‖G x‖ / 2)| ≤ (Real.log 2 + C)/2 →
      |lg n (F ζ) - (Real.log ‖G ζ‖ / 2 - σ * J ζ)| < ε := by
    intro F σ hF F0 hFd hFm
    let f : ℝ → ℝ := fun h => lg n (F (x + h * Complex.I)) - (Real.log ‖G (x + h * Complex.I)‖ / 2 - σ * J (x + h * Complex.I))
    have hf : ∀ h ∈ uIcc 0 y, HasDerivWithinAt f (-(logDeriv F (x + h * Complex.I) / n -
        (logDeriv G (x + h * Complex.I) / 2 + σ * d (x + h * Complex.I))).im) (uIcc 0 y) h := fun h hh => by
      have hz := seg h hh
      have hzU := K₁U hz
      have h1 := (log_vertical (hF.differentiableAt (hU.mem_nhds hzU)) (F0 _ hz)).div_const (n:ℝ)
      have h2 := (log_vertical (hG.differentiableAt (hU.mem_nhds hzU)) (hG0 _ hzU)).div_const 2
      have h3 := hJ _ hzU
      have r1 : ((x:ℂ) + h * Complex.I).re = x := by simp
      have r2 : ((x:ℂ) + h * Complex.I).im = h := by simp
      rw [r1, r2] at h3
      have h4 : HasDerivAt f _ h := h1.sub (h2.sub (h3.const_mul σ))
      refine HasDerivAt.hasDerivWithinAt ?_
      convert h4 using 1
      have r3 : (logDeriv F (x + h * Complex.I) / (n:ℂ)).im = (logDeriv F (x + h * Complex.I)).im / n := by
        rw [show (n:ℂ) = ((n:ℝ):ℂ) by push_cast; rfl, Complex.div_ofReal_im]
      have r4 : (logDeriv G (x + h * Complex.I) / 2).im = (logDeriv G (x + h * Complex.I)).im / 2 := by
        rw [show (2:ℂ) = ((2:ℝ):ℂ) by push_cast; rfl, Complex.div_ofReal_im]
      rw [Complex.sub_im, Complex.add_im, r3, r4, Complex.im_ofReal_mul]
      ring
    have h1 := (convex_uIcc 0 y).norm_image_sub_le_of_norm_hasDerivWithin_le hf (C := ε₁) (fun h hh => ?_) left_mem_uIcc
      right_mem_uIcc
    · have h2 : f 0 = (Real.log ‖F x‖ - n * (Real.log ‖G x‖ / 2))/n := by
        change lg n (F (x + (0:ℝ) * Complex.I)) - (Real.log ‖G (x + (0:ℝ) * Complex.I)‖ / 2 - σ * J (x + (0:ℝ) * Complex.I)) = _
        rw [Complex.ofReal_zero, zero_mul, add_zero, J0 x (K₁U hx1)]
        unfold lg
        field_simp
        ring
      have h3 : |f 0| < ε/2 := by
        rw [h2, abs_div, abs_of_pos n0]
        exact (div_le_div_of_nonneg_right hFm n0.le).trans_lt mid2
      have h4 : f y = lg n (F ζ) - (Real.log ‖G ζ‖ / 2 - σ * J ζ) := by rw [hζe]
      rw [← h4]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at h1
      have h5 : ε₁ * |y| ≤ ε/2 := (mul_le_mul_of_nonneg_left (hM ζ hζ) ε₁0.le).trans hεM
      calc |f y| = |(f y - f 0) + f 0| := by rw [sub_add_cancel]
        _ ≤ |f y - f 0| + |f 0| := abs_add_le _ _
        _ < ε := by linarith
    · rw [norm_neg]
      exact (Complex.abs_im_le_norm _).trans (hFd _ (seg h hh)).le
  have hζ1 : ζ ∈ K₁ := by rw [hζe]; exact seg y right_mem_uIcc
  refine ⟨⟨(hs ζ hζ1).1, ?_⟩, (hs ζ hζ1).2.1, ?_⟩
  · have h1 := key A (-1) hA (fun z hz => (hs z hz).1) (fun z hz => by
      have h2 := (hs z hz).2.2.2
      rwa [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg]) mid.1
    rwa [neg_one_mul, sub_neg_eq_add] at h1
  · have h1 := key B 1 hB (fun z hz => (hs z hz).2.1) (fun z hz => by
      have h2 := (hs z hz).2.2.1
      rwa [Complex.ofReal_one, one_mul]) mid.2
    rwa [one_mul] at h1

end Vertical

#print axioms submean
#print axioms MeanZero.prob
#print axioms split_core
#print axioms int_core
end XXZ.AnnalsGibbs.TBA.Inv
end
