import Bridge.StepsImpAxis

/-!
(6.12), 13c_distinct.tex:148-154, and the contradiction that is derived from it, 13c_distinct.tex:155-169, for the functions
F_ij(δ) = Z_{j-i}(δ + (i+j)η) of the chains (`minorZ`), with Z_d(y, b, z) of (6.7).

Parameters: all real z, all real b ≠ 0 and all d ≥ 2.  The weight W is the rational one with η = i (Δ = 1), the sine weight with
η = it, t > 0 (Δ = cosh t), or the sinh weight with η = iπα, α irrational (Δ = cos πα).  The common hypothesis is φ(-2iη) ≠ 0 for
all integers i ≠ 0: the endpoint factors φ(-δ - 2iη) of the nonzero indices do not vanish at δ = 0 (13c_distinct.tex:134-138).
`clean_rational`, `clean_trigonometric` and `clean_irrational` prove it for the three weights.

* `fZ`: the function f of (6.10), Z_1 = e^{bf} (`one_site_fZ`).
* `stationary`: if ∂_b F_0d = H F_0d in a punctured neighbourhood of δ = 0 with a function H that is meromorphic at 0, then
  F_{-1,d} ≠ 0, F_{1,d} ≠ 0 and (6.12) hold in a punctured neighbourhood of δ = 0.  `stationary_isotropic` is the case Δ = 1 and
  `stationary_easyAxis` the case Δ > 1.
* `no_log_isotropic`, `no_log_easyAxis`: for Δ ≥ 1 no such H exists.  So (6.12) is, as in the paper, a step of a proof by
  contradiction.  For irrational 0 < α ≤ 1/2 the corresponding theorem is `Imp.Impurity.no_log` with v = 1, which is stated for
  F_0d/F_01 (F_01 = e^{bf_-}, so ∂_b log F_01 = f_- is meromorphic), used with `ImpZ.impurity`.

In a punctured neighbourhood of δ = 0 the F_ij are real analytic in b (`analytic_Z`), so the derivatives in b exist.

Proof.  Put f_± = f(δ ± η) and E = e^{b(f_+ - f_-)}.  By (6.9) and (6.10) F_{-1,1} F_0d = e^{bf_-} (F_{-1,d} E + F_{1,d}).  For
b ≠ 0 the function E satisfies no polynomial relation over the germs that are meromorphic at 0, and the comparison of the
coefficients of E and 1 in ∂_b F_0d = H F_0d gives (6.12).  The comparison (`Distinct.Form.Regular.stationary`) and the descent
from d to 2 (`Distinct.Form.descent`) are theorems of StringsIX on functions with the properties of Lemma 6.3, (6.9) and (6.10).
`all_sources` proves these properties for Z_d, and `row_isotropic` and `row_easyAxis` give the first row of (6.11).
-/

set_option autoImplicit false

noncomputable section
open Filter MeasureTheory
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Distinct.ColumnTrace.Charge.Grid.Impurity (Z)
open Distinct.ColumnTrace.Charge.Grid.Impurity.SeriesEnd (all_sources)
open Distinct (Good Source Separated)
open Distinct.Impurity (clean)

variable {W : Q.Weights}

/-! ### The function f and the endpoint factors -/

/-- f(y) = [1](φ'(y+η)/φ(y+η) - φ'(y-η)/φ(y-η)) of (6.10) for the weight W, with φ(w) = 𝗌(w/2) and [1] = 𝗌(η). -/
def fZ (W : Q.Weights) (y : ℂ) : ℂ :=
  W.s W.η * (logDeriv (Distinct.phi W) (y + W.η) - logDeriv (Distinct.phi W) (y - W.η))

/-- (6.10) with `fZ`: Z_1(y) = e^{bf(y)} for all real b and z. -/
theorem one_site_fZ (hp : W = Q.rational ∨ (∃ t : ℝ, W = Q.trigonometric t) ∨ ∃ t : ℝ, W = Q.hyperbolic t)
    (hw : W.s W.η ≠ 0) (z b : ℝ) {y : ℂ} (hy : Good W 1 y) : Z W z b 1 y = Complex.exp (b * fZ W y) :=
  one_site hp hw z b hy

/-- If φ(-2iη) ≠ 0 for all integers i ≠ 0, then φ(nη) ≠ 0 for all integers n ≠ 0, because 𝗌(w) = 0 implies 𝗌(2w) = 0. -/
theorem separated_of_clean (hp : W = Q.rational ∨ (∃ t : ℝ, W = Q.trigonometric t) ∨ ∃ t : ℝ, W = Q.hyperbolic t)
    (hc : ∀ i : ℤ, i ≠ 0 → clean W i 0) : Separated W 0 := by
  intro n hn h
  refine hc (-n) (neg_ne_zero.2 hn) ?_
  have e : (-(0:ℂ) - 2 * ((-n : ℤ) : ℂ) * W.η) / 2 = 2 * ((n * W.η + Complex.I * ((0:ℝ):ℂ)) / 2) := by push_cast; ring
  unfold Distinct.phi at h ⊢
  rw [e]
  generalize (n * W.η + Complex.I * ((0:ℝ):ℂ)) / 2 = w at h
  rcases hp with rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · change w = 0 at h
    change 2 * w = 0
    rw [h, mul_zero]
  · change Complex.sin w = 0 at h
    change Complex.sin (2 * w) = 0
    rw [Complex.sin_two_mul, h, mul_zero, zero_mul]
  · change Complex.sinh w = 0 at h
    change Complex.sinh (2 * w) = 0
    rw [Complex.sinh_two_mul, h, mul_zero, zero_mul]

/-- The endpoint factors of the nonzero indices do not vanish at δ = 0: the rational weight, Δ = 1. -/
theorem clean_rational (i : ℤ) (hi : i ≠ 0) : clean Q.rational i 0 := Distinct.clean_zero Distinct.separated_linear hi

/-- The endpoint factors of the nonzero indices do not vanish at δ = 0: the sine weight, Δ = cosh t > 1. -/
theorem clean_trigonometric {t : ℝ} (ht : 0 < t) (i : ℤ) (hi : i ≠ 0) : clean (Q.trigonometric t) i 0 :=
  Distinct.clean_zero (Distinct.separated_sin ht.ne') hi

/-- The endpoint factors of the nonzero indices do not vanish at δ = 0: the sinh weight, Δ = cos πα with α irrational. -/
theorem clean_irrational {α : ℝ} (hα : Irrational α) (i : ℤ) (hi : i ≠ 0) : clean (Q.hyperbolic (π * α)) i 0 :=
  Distinct.clean_zero (Distinct.separated_sinh_zero (by rwa [mul_div_cancel_left₀ _ Real.pi_ne_zero])) hi

/-! ### (6.12) -/

section Coefficients
variable {b z : ℝ} {P : Source W b} (hP : P.Z = Z W z)
include hP

/-- F_ij in the notation of StringsIX. -/
theorem minorZ_source {i j : ℤ} (h : i ≤ j) (u : ℝ) (δ : ℂ) : minorZ W z u i j δ = Distinct.minor (P.Z u) W.η i j δ := by
  rw [minorZ_le z u h, hP]

/-- ∂_b F_ij in the notation of StringsIX. -/
theorem deriv_source {i j : ℤ} (h : i ≤ j) {δ : ℂ} (hi : clean W i δ) (hj : clean W j δ) :
    deriv (fun b : ℝ => minorZ W z b i j δ) b = Distinct.minor P.Zb W.η i j δ := by
  simp only [minorZ_source hP h]
  exact (P.pair_deriv h hi hj).deriv

/-- The comparison of the coefficients of E and 1 (13c_distinct.tex:148-150): if ∂_b F_0d = H F_0d near δ = 0 with H meromorphic
at 0 and b ≠ 0, then (∂_b F_{-1,d} + (f_+ - f_-) F_{-1,d}) F_{1,d} = (∂_b F_{1,d}) F_{-1,d} near δ = 0. -/
theorem form_stationary (hs : Separated W 0) (hI : P.Identities) (hb : b ≠ 0) {d : ℕ} (hd : 0 < d) {H : ℂ → ℂ}
    (hH : MeromorphicAt H 0)
    (h : ∀ᶠ δ in 𝓝[≠] (0:ℂ), deriv (fun b : ℝ => minorZ W z b 0 d δ) b = H δ * minorZ W z b 0 d δ) :
    ((P.impurity hs).form _ (Distinct.difference_meromorphic W) d).Stationary := by
  refine Distinct.Form.Regular.stationary (E := Distinct.exponential (Distinct.plus W) (Distinct.minus W) b) ?_
    (Distinct.gap_independent W hs.nonzero (Complex.ofReal_ne_zero.2 hb))
  refine ⟨_, hH.sub ((P.impurity hs).common_meromorphic (Distinct.minus_meromorphic W)), ?_⟩
  filter_upwards [h, (hI.family hs).plucker.split (Distinct.difference_meromorphic W) hd,
    (P.impurity hs).common_ne (Distinct.minus W) b, Distinct.clean_eventually hs.nonzero 0,
    Distinct.clean_eventually hs.nonzero d] with δ h1 h2 h3 h4 h5
  have e1 : Distinct.minor (P.Z b) W.η 0 d δ = _ := h2.1
  have e2 : Distinct.minor P.Zb W.η 0 d δ = _ := h2.2
  rw [deriv_source hP (by omega) h4 h5, minorZ_source hP (by omega), e1, e2] at h1
  refine mul_left_cancel₀ h3 ?_
  simp only [Pi.sub_apply]
  linear_combination h1

end Coefficients

/-- **(6.12)**, 13c_distinct.tex:148-154, for all real z, all real b ≠ 0 and all d ≥ 2.  If ∂_b F_0d = H F_0d in a punctured
neighbourhood of δ = 0 with a function H that is meromorphic at 0, then in a punctured neighbourhood of δ = 0 the numbers
F_{-1,d}(δ) and F_{1,d}(δ) are not zero and ∂_b log F_{-1,d}(δ) + f(δ+η) = ∂_b log F_{1,d}(δ) + f(δ-η).  The hypothesis hc holds
for Δ = 1, for Δ > 1 and at irrational angles: `clean_rational`, `clean_trigonometric`, `clean_irrational`. -/
theorem stationary (hp : W = Q.rational ∨ (∃ t : ℝ, W = Q.trigonometric t) ∨ ∃ t : ℝ, W = Q.hyperbolic t)
    (hc : ∀ i : ℤ, i ≠ 0 → clean W i 0) (z : ℝ) {b : ℝ} (hb : b ≠ 0) {d : ℕ} (hd : 2 ≤ d) {H : ℂ → ℂ}
    (hH : MeromorphicAt H 0)
    (h : ∀ᶠ δ in 𝓝[≠] (0:ℂ), deriv (fun b : ℝ => minorZ W z b 0 d δ) b = H δ * minorZ W z b 0 d δ) :
    ∀ᶠ δ in 𝓝[≠] (0:ℂ), minorZ W z b (-1) d δ ≠ 0 ∧ minorZ W z b 1 d δ ≠ 0 ∧
      logDeriv (fun b : ℝ => minorZ W z b (-1) d δ) b + fZ W (δ + W.η) =
        logDeriv (fun b : ℝ => minorZ W z b 1 d δ) b + fZ W (δ - W.η) := by
  have hs := separated_of_clean hp hc
  obtain ⟨P, hP, -, hI⟩ := all_sources hp hs.nonzero (StringsIX.TraceLimit.ends fun t => temperatures z _ t) b
  filter_upwards [form_stationary hP hs hI hb (by omega) hH h, Distinct.clean_eventually hs.nonzero (-1),
    Distinct.clean_eventually hs.nonzero 1, Distinct.clean_eventually hs.nonzero d,
    (P.impurity hs).nonzero (by omega : (-1:ℤ) < d) (by norm_num) (by omega),
    (P.impurity hs).nonzero (by omega : (1:ℤ) < d) (by norm_num) (by omega)] with δ h1 h2 h3 h4 h5 h6
  rw [logDeriv_apply, logDeriv_apply, deriv_source hP (by omega) h2 h4, deriv_source hP (by omega) h3 h4,
    minorZ_source hP (by omega), minorZ_source hP (by omega)]
  refine ⟨h5, h6, ?_⟩
  simp only [Distinct.Impurity.form, max_eq_left (by omega : 1 ≤ d)] at h1
  change (Distinct.minor P.Zb W.η (-1) d δ + (fZ W (δ + W.η) - fZ W (δ - W.η)) * Distinct.minor (P.Z b) W.η (-1) d δ) *
    Distinct.minor (P.Z b) W.η 1 d δ = Distinct.minor P.Zb W.η 1 d δ * Distinct.minor (P.Z b) W.η (-1) d δ at h1
  change Distinct.minor (P.Z b) W.η (-1) d δ ≠ 0 at h5
  change Distinct.minor (P.Z b) W.η 1 d δ ≠ 0 at h6
  field_simp
  linear_combination h1

/-- **(6.12) at Δ = 1**, where η = i, for all real z, all real b ≠ 0 and all d ≥ 2. -/
theorem stationary_isotropic (z : ℝ) {b : ℝ} (hb : b ≠ 0) {d : ℕ} (hd : 2 ≤ d) {H : ℂ → ℂ} (hH : MeromorphicAt H 0)
    (h : ∀ᶠ δ in 𝓝[≠] (0:ℂ), deriv (fun b : ℝ => minorZ Q.rational z b 0 d δ) b = H δ * minorZ Q.rational z b 0 d δ) :
    ∀ᶠ δ in 𝓝[≠] (0:ℂ), minorZ Q.rational z b (-1) d δ ≠ 0 ∧ minorZ Q.rational z b 1 d δ ≠ 0 ∧
      logDeriv (fun b : ℝ => minorZ Q.rational z b (-1) d δ) b + fZ Q.rational (δ + Complex.I) =
        logDeriv (fun b : ℝ => minorZ Q.rational z b 1 d δ) b + fZ Q.rational (δ - Complex.I) :=
  stationary (.inl rfl) clean_rational z hb hd hH h

/-- **(6.12) for Δ > 1**, where η = it with t = arcosh Δ, for all real z, all real b ≠ 0 and all d ≥ 2. -/
theorem stationary_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) (z : ℝ) {b : ℝ} (hb : b ≠ 0) {d : ℕ} (hd : 2 ≤ d) {H : ℂ → ℂ}
    (hH : MeromorphicAt H 0)
    (h : ∀ᶠ δ in 𝓝[≠] (0:ℂ), deriv (fun b : ℝ => minorZ (Q.trigonometric (Real.arcosh Δ)) z b 0 d δ) b =
      H δ * minorZ (Q.trigonometric (Real.arcosh Δ)) z b 0 d δ) :
    let W := Q.trigonometric (Real.arcosh Δ)
    ∀ᶠ δ in 𝓝[≠] (0:ℂ), minorZ W z b (-1) d δ ≠ 0 ∧ minorZ W z b 1 d δ ≠ 0 ∧
      logDeriv (fun b : ℝ => minorZ W z b (-1) d δ) b + fZ W (δ + Complex.I * Real.arcosh Δ) =
        logDeriv (fun b : ℝ => minorZ W z b 1 d δ) b + fZ W (δ - Complex.I * Real.arcosh Δ) :=
  stationary (.inr (.inl ⟨_, rfl⟩)) (clean_trigonometric (Real.arcosh_pos hΔ)) z hb hd hH h

/-! ### The descent from d to 2 and the first row -/

/-- The descent δ → δ - 2η from d to 2 and the contradiction with the first row of (6.11) (13c_distinct.tex:155-169).  The first
row, e^{l(x)} = Z_1(x) Z_3(x)/(Z_1(x+2η) Z_1(x-2η)) with ∂_b l = cT, c ≠ 0 and T > 0, is an explicit hypothesis here; for Δ ≥ 1 it
is proved in `row_isotropic` and `row_easyAxis`. -/
theorem no_log_of_row (hp : W = Q.rational ∨ (∃ t : ℝ, W = Q.trigonometric t) ∨ ∃ t : ℝ, W = Q.hyperbolic t)
    (hc : ∀ i : ℤ, i ≠ 0 → clean W i 0) {z b : ℝ} (hb : b ≠ 0) {l : ℝ → ℝ → ℝ} {T : ℝ → ℝ} {c : ℝ} (hc0 : c ≠ 0)
    (hT : ∀ x, 0 < T x) (hl : ∀ x, HasDerivAt (fun b => l b x) (c * T x) b)
    (hrow : ∀ b x : ℝ, ((Real.exp (l b x) : ℝ) : ℂ) =
      Z W z b 1 x * Z W z b 3 x / (Z W z b 1 (x + 2 * W.η) * Z W z b 1 (x - 2 * W.η)))
    {d : ℕ} (hd : 2 ≤ d) {H : ℂ → ℂ} (hH : MeromorphicAt H 0) :
    ¬ ∀ᶠ δ in 𝓝[≠] (0:ℂ), deriv (fun b : ℝ => minorZ W z b 0 d δ) b = H δ * minorZ W z b 0 d δ := by
  intro h
  have hs := separated_of_clean hp hc
  obtain ⟨P, hP, -, hI⟩ := all_sources hp hs.nonzero (StringsIX.TraceLimit.ends fun t => temperatures z _ t) b
  have hc' : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc0
  have hE : (Distinct.firstShape hc').Equation P T := fun x _ => by
    refine ⟨fun u => (l u x : ℂ), ?_, Eventually.of_forall fun u => ?_⟩
    · have h1 := (hl x).ofReal_comp
      rw [Complex.ofReal_mul] at h1
      exact h1
    · have e : (Distinct.firstShape hc').xi x = x := by
        change (x:ℂ) + Complex.I * ((0:ℝ):ℂ) = x
        rw [Complex.ofReal_zero, mul_zero, add_zero]
      have h1 := hrow u x
      have h2 : Z W z u 1 (x + 2 * W.η) * Z W z u 1 (x - 2 * W.η) ≠ 0 := fun h0 => by
        rw [h0, div_zero] at h1
        exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne' h1
      rw [e, hP, ← Complex.ofReal_exp]
      exact ((eq_div_iff h2).1 h1).symm
  obtain ⟨F⟩ := hI.first hs hc' hT (hE.realizes hs)
  exact Distinct.Form.descent ((P.impurity hs).form _ (Distinct.difference_meromorphic W))
    (Distinct.gap_independent W hs.nonzero (Complex.ofReal_ne_zero.2 hb)) F.initial
    (fun j hj => (hI.family hs).plucker.shift _ (Distinct.minus_meromorphic W) (Distinct.translated_difference W _) hj
      (((P.endpoints hs).global hs.nonzero).region (Distinct.difference_meromorphic W) (Distinct.Away.difference W) (j+1)))
    hd (form_stationary hP hs hI hb (by omega) hH h)

/-- **∂_b log F_0d is not meromorphic at δ = 0 for Δ = 1** (13c_distinct.tex:148-169): for all real z, all real b ≠ 0 and all
d ≥ 2 no function H that is meromorphic at 0 satisfies ∂_b F_0d = H F_0d in a punctured neighbourhood of 0. -/
theorem no_log_isotropic (z : ℝ) {b : ℝ} (hb : b ≠ 0) {d : ℕ} (hd : 2 ≤ d) {H : ℂ → ℂ} (hH : MeromorphicAt H 0) :
    ¬ ∀ᶠ δ in 𝓝[≠] (0:ℂ), deriv (fun b : ℝ => minorZ Q.rational z b 0 d δ) b = H δ * minorZ Q.rational z b 0 d δ := by
  have hl := lineModel.nonlinear
  have hT := lineModel.linear
  rw [line_kernels.1] at hl hT
  have k := fun b x => row_isotropic hl hT b z le_rfl x
  refine no_log_of_row (.inl rfl) clean_rational hb (mul_ne_zero four_ne_zero Real.pi_ne_zero)
    (fun x => lineModel.T_pos z b 0 x) (fun x => (k b x).2) (fun b x => ?_) hd hH
  have h1 := (k b x).1
  rw [show ((1:ℕ):ℂ) + 1 = 2 by norm_num] at h1
  exact h1

/-- **∂_b log F_0d is not meromorphic at δ = 0 for Δ > 1** (13c_distinct.tex:148-169), η = it with t = arcosh Δ: for all real z,
all real b ≠ 0 and all d ≥ 2 no function H that is meromorphic at 0 satisfies ∂_b F_0d = H F_0d in a punctured neighbourhood
of 0. -/
theorem no_log_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) (z : ℝ) {b : ℝ} (hb : b ≠ 0) {d : ℕ} (hd : 2 ≤ d) {H : ℂ → ℂ}
    (hH : MeromorphicAt H 0) :
    ¬ ∀ᶠ δ in 𝓝[≠] (0:ℂ), deriv (fun b : ℝ => minorZ (Q.trigonometric (Real.arcosh Δ)) z b 0 d δ) b =
      H δ * minorZ (Q.trigonometric (Real.arcosh Δ)) z b 0 d δ := by
  have ht := Real.arcosh_pos hΔ
  have k := fun b x => row_easyAxis hΔ (circleModel Δ hΔ).nonlinear (circleModel Δ hΔ).linear b z le_rfl x
  refine no_log_of_row (.inr (.inl ⟨_, rfl⟩)) (clean_trigonometric ht) hb
    (mul_ne_zero (mul_ne_zero four_ne_zero Real.pi_ne_zero) (Real.sinh_pos_iff.2 ht).ne')
    (fun x => (circleModel Δ hΔ).T_pos z b 0 x) (fun x => (k b x).2) (fun b x => ?_) hd hH
  have h1 := (k b x).1
  rw [show ((1:ℕ):ℂ) + 1 = 2 by norm_num] at h1
  exact h1

#print axioms stationary
#print axioms stationary_isotropic
#print axioms stationary_easyAxis
#print axioms no_log_isotropic
#print axioms no_log_easyAxis
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
