import AnnalsGibbs.ClaudeTBACharM

/-!
A finite measure m on X × ℝ that is invariant under v ↦ -v is determined by the differences
Λ_k(nt+y) - Λ_k(nt-y), n ≥ 1, 0 ≤ y ≤ t, of the transforms Λ_k of its logarithmic potential.
For two such measures the difference of the Λ_k is even and symmetric about every nt, so it has period
2t; for k ≠ 0 it is, up to a constant, a function vanishing at infinity.  The case k = 0 uses second
differences.  This replaces the argument with normal derivatives after (5.13).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Axis

/-- F_τ(r) = ∫₀^r e^{-τs} ds. -/
def Fr (τ r : ℝ) : ℝ := ∫ s in (0:ℝ)..r, Real.exp (-(τ * s))

theorem Fr_int (τ a b : ℝ) : IntervalIntegrable (fun s => Real.exp (-(τ * s))) volume a b :=
  Continuous.intervalIntegrable (by fun_prop) _ _

theorem continuous_Fr (τ : ℝ) : Continuous (Fr τ) :=
  intervalIntegral.continuous_primitive (fun a b => Fr_int τ a b) 0

theorem Fr_sub (τ a b : ℝ) : Fr τ b - Fr τ a = ∫ s in a..b, Real.exp (-(τ * s)) :=
  intervalIntegral.integral_interval_sub_left (Fr_int _ _ _) (Fr_int _ _ _)

theorem Fr_lip {τ : ℝ} (hτ : 0 ≤ τ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Fr τ b - Fr τ a| ≤ |b - a| := by
  rw [Fr_sub, ← Real.norm_eq_abs, ← one_mul |b - a|]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
  have h1 : 0 < s := (le_min ha hb).trans_lt hs.1
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  have := mul_nonneg hτ h1.le
  linarith

theorem Fr_zero (r : ℝ) : Fr 0 r = r := by simp [Fr]

theorem Fr_pos {τ : ℝ} (hτ : 0 < τ) (r : ℝ) : Fr τ r = (1 - Real.exp (-(τ * r))) / τ := by
  have h : ∀ s ∈ uIcc (0:ℝ) r, HasDerivAt (fun s => -Real.exp (-(τ * s)) / τ) (Real.exp (-(τ * s))) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => -(τ * s)) (-τ) s := by
      have h := ((hasDerivAt_id s).const_mul τ).neg
      rw [mul_one] at h
      exact h
    refine ((h1.exp.neg).div_const τ).congr_deriv ?_
    field_simp
  unfold Fr
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (Fr_int _ _ _)]
  simp only [mul_zero, neg_zero, Real.exp_zero]
  ring

/-- Reflections about nt for n ≥ 0 make a function 2t-periodic. -/
theorem periodic_of_reflect {g : ℝ → ℂ} {t : ℝ} (ht : 0 < t) (he : ∀ u, g (-u) = g u)
    (hr : ∀ n : ℕ, 1 ≤ n → ∀ y ∈ Icc (0:ℝ) t, g (n * t + y) = g (n * t - y)) (u : ℝ) :
    g (u + 2 * t) = g u := by
  have pos : ∀ u, 0 ≤ u → g (u + 2 * t) = g u := by
    intro u hu
    set n := ⌊u / t⌋₊ with hn
    have h1 : (n:ℝ) * t ≤ u := by
      have := Nat.floor_le (div_nonneg hu ht.le); rwa [le_div_iff₀ ht] at this
    have h2 : u < (n + 1) * t := by
      have := Nat.lt_floor_add_one (u / t); rwa [div_lt_iff₀ ht] at this
    have e1 := hr (n+2) (by omega) (u - n * t) ⟨by linarith, by linarith⟩
    have e2 := hr (n+1) (by omega) (t - (u - n * t)) ⟨by linarith, by linarith⟩
    push_cast at e1 e2
    rw [show ((n:ℝ) + 2) * t + (u - n * t) = u + 2 * t by ring,
      show ((n:ℝ) + 2) * t - (u - n * t) = ((n:ℝ) + 1) * t + (t - (u - n * t)) by ring] at e1
    rw [show ((n:ℝ) + 1) * t - (t - (u - n * t)) = u by ring] at e2
    rw [e1, e2]
  rcases le_total 0 u with h | h
  · exact pos u h
  · rcases le_total u (-(2 * t)) with h1 | h1
    · have h2 := pos (-(u + 2 * t)) (by linarith)
      rw [show -(u + 2 * t) + 2 * t = -u by ring, he, he] at h2
      exact h2.symm
    · have h3 := hr 1 le_rfl
      simp only [Nat.cast_one, one_mul] at h3
      rcases le_total 0 (t + u) with h4 | h4
      · have h5 := h3 (t + u) ⟨h4, by linarith⟩
        rw [show t + (t + u) = u + 2 * t by ring, show t - (t + u) = -u by ring, he] at h5
        exact h5
      · have h5 := h3 (-(t + u)) ⟨by linarith, by linarith⟩
        rw [show t + -(t + u) = -u by ring, show t - -(t + u) = u + 2 * t by ring, he] at h5
        exact h5.symm

/-- A periodic function that tends to zero vanishes. -/
theorem zero_of_periodic {g : ℝ → ℂ} {t : ℝ} (ht : 0 < t) (hp : ∀ u, g (u + 2 * t) = g u)
    (h0 : Tendsto g atTop (𝓝 0)) (u : ℝ) : g u = 0 := by
  have h1 : ∀ n : ℕ, g (u + n * (2 * t)) = g u := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← ih, ← hp (u + n * (2 * t))]
      congr 1; push_cast; ring
  have h2 : Tendsto (fun n : ℕ => u + n * (2 * t)) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (by positivity))
  have h3 := h0.comp h2
  simp only [Function.comp_def, h1] at h3
  exact tendsto_nhds_unique tendsto_const_nhds h3

/-- ∫ e^{iqu} e^{-τ|u-v|} du = e^{iqv} 2τ/(τ²+q²). -/
theorem laplace_shift {τ : ℝ} (hτ : 0 < τ) (q v : ℝ) :
    Integrable (fun u : ℝ => Complex.exp (q * u * Complex.I) * (Real.exp (-(τ * |u - v|)) : ℂ)) ∧
    ∫ u : ℝ, Complex.exp (q * u * Complex.I) * (Real.exp (-(τ * |u - v|)) : ℂ) =
      Complex.exp (q * v * Complex.I) * ((2 * τ / (τ^2 + q^2) : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := laplace_transform (q / τ)
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ, f = fun u : ℝ =>
    Complex.exp (q * u * Complex.I) * (Real.exp (-(τ * |u - v|)) : ℂ) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℂ, φ = fun x : ℝ =>
    Complex.exp (((q / τ : ℝ) : ℂ) * x * Complex.I) * (Real.exp (-|x|) : ℂ) := ⟨_, rfl⟩
  have e : ∀ u : ℝ, f (u + v) = Complex.exp (q * v * Complex.I) * φ (τ * u) := by
    intro u
    rw [hf, hφ]
    change Complex.exp (q * ((u + v : ℝ) : ℂ) * Complex.I) * (Real.exp (-(τ * |(u + v) - v|)) : ℂ) =
      Complex.exp (q * v * Complex.I) * (Complex.exp (((q / τ : ℝ) : ℂ) * ((τ * u : ℝ) : ℂ) * Complex.I) *
        (Real.exp (-|τ * u|) : ℂ))
    rw [← mul_assoc, ← Complex.exp_add, add_sub_cancel_right, abs_mul, abs_of_pos hτ]
    congr 2
    have : (τ:ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
    push_cast
    field_simp
    ring
  have h1' : Integrable φ := by rw [hφ]; exact h1
  have h2' : ∫ x, φ x = 2 / (1 + ((q / τ : ℝ) : ℂ)^2) := by rw [hφ]; exact h2
  have h3 : Integrable fun u => f (u + v) := by
    rw [funext e]
    exact (h1'.comp_mul_left' hτ.ne').const_mul _
  have h4 : ∫ u, f u = Complex.exp (q * v * Complex.I) * ((2 * τ / (τ^2 + q^2) : ℝ) : ℂ) := by
    rw [← integral_add_right_eq_self f v, funext e, integral_const_mul,
      Measure.integral_comp_mul_left φ τ, h2', abs_of_pos (inv_pos.2 hτ), Complex.real_smul]
    congr 1
    have h7 : τ^2 + q^2 ≠ 0 := by positivity
    have h6 : 1 + (q/τ)^2 ≠ 0 := by positivity
    have h8 : τ⁻¹ * (2 / (1 + (q/τ)^2)) = 2 * τ / (τ^2 + q^2) := by field_simp
    rw [← h8]
    push_cast
    ring
  rw [← hf]
  refine ⟨?_, h4⟩
  have h5 := h3.comp_sub_right v
  simpa using h5

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

namespace Chars
variable (Γ : Chars X μ) (m m' : Measure (X × ℝ)) [IsFiniteMeasure m] [IsFiniteMeasure m']

/-- Λ_k(u) = ∫ c_k(x') [F(|u-v|) - F(|v|)] dm(x',v), F = F_{|k|}: up to the factor π the transform of
the potential difference V(·+iu) - V(·) of the measure m. -/
def Lam (k : Γ.ι) (u : ℝ) : ℂ :=
  ∫ p, Γ.c k p.1 * ((Fr (Γ.τ k) |u - p.2| - Fr (Γ.τ k) |p.2| : ℝ) : ℂ) ∂m

theorem Lam_int (k : Γ.ι) (u : ℝ) :
    Integrable (fun p : X × ℝ => Γ.c k p.1 * ((Fr (Γ.τ k) |u - p.2| - Fr (Γ.τ k) |p.2| : ℝ) : ℂ)) m := by
  have h1 := Γ.cont k
  have h2 := continuous_Fr (Γ.τ k)
  refine (integrable_const |u|).mono' (by fun_prop) (Eventually.of_forall fun p => ?_)
  rw [norm_mul, Γ.norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (Fr_lip (Γ.τ_nonneg k) (abs_nonneg _) (abs_nonneg _)).trans ?_
  have := abs_abs_sub_abs_le_abs_sub (u - p.2) (-p.2)
  rwa [abs_neg, sub_neg_eq_add, sub_add_cancel] at this

theorem Lam_sub (k : Γ.ι) (u u' : ℝ) : Γ.Lam m k u - Γ.Lam m k u' =
    ∫ p, Γ.c k p.1 * ((Fr (Γ.τ k) |u - p.2| - Fr (Γ.τ k) |u' - p.2| : ℝ) : ℂ) ∂m := by
  unfold Lam
  rw [← integral_sub (Γ.Lam_int m k u) (Γ.Lam_int m k u')]
  congr 1; funext p; push_cast; ring

theorem Lam_lip (k : Γ.ι) (u u' : ℝ) : ‖Γ.Lam m k u - Γ.Lam m k u'‖ ≤ |u - u'| * m.real univ := by
  rw [Γ.Lam_sub]
  refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun p => ?_)
  rw [norm_mul, Γ.norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (Fr_lip (Γ.τ_nonneg k) (abs_nonneg _) (abs_nonneg _)).trans ?_
  have := abs_abs_sub_abs_le_abs_sub (u - p.2) (u' - p.2)
  rwa [sub_sub_sub_cancel_right] at this

theorem continuous_Lam (k : Γ.ι) : Continuous (Γ.Lam m k) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨m.real univ, measureReal_nonneg⟩) fun u u' => ?_).continuous
  rw [dist_eq_norm, Real.dist_eq, mul_comm]
  exact Γ.Lam_lip m k u u'

variable {m m'} in
/-- For m invariant under v ↦ -v the function Λ_k is even. -/
theorem Lam_even (hs : m.map (fun p : X × ℝ => (p.1, -p.2)) = m) (k : Γ.ι) (u : ℝ) :
    Γ.Lam m k (-u) = Γ.Lam m k u := by
  have h1 := Γ.cont k
  have h2 := continuous_Fr (Γ.τ k)
  have hm : Measurable (fun p : X × ℝ => (p.1, -p.2)) := by fun_prop
  unfold Lam
  conv_lhs => rw [← hs]
  rw [integral_map hm.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  change Γ.c k p.1 * ((Fr (Γ.τ k) |-u - -p.2| - Fr (Γ.τ k) |-p.2| : ℝ) : ℂ) = _
  rw [show -u - -p.2 = -(u - p.2) by ring, abs_neg, abs_neg]

/-- ∫ c_k(x') e^{-|k||u-v|} dm. -/
def Ex (k : Γ.ι) (u : ℝ) : ℂ := ∫ p, Γ.c k p.1 * (Real.exp (-(Γ.τ k * |u - p.2|)) : ℂ) ∂m

theorem norm_Ex (k : Γ.ι) (u : ℝ) (p : X × ℝ) :
    ‖Γ.c k p.1 * (Real.exp (-(Γ.τ k * |u - p.2|)) : ℂ)‖ = Real.exp (-(Γ.τ k * |u - p.2|)) := by
  rw [norm_mul, Γ.norm, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem exp_le (k : Γ.ι) (u v : ℝ) : Real.exp (-(Γ.τ k * |u - v|)) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  have := mul_nonneg (Γ.τ_nonneg k) (abs_nonneg (u - v))
  linarith

theorem Ex_int (k : Γ.ι) (u : ℝ) :
    Integrable (fun p : X × ℝ => Γ.c k p.1 * (Real.exp (-(Γ.τ k * |u - p.2|)) : ℂ)) m := by
  have h1 := Γ.cont k
  refine (integrable_const (1:ℝ)).mono' (by fun_prop) (Eventually.of_forall fun p => ?_)
  rw [Γ.norm_Ex]; exact Γ.exp_le k u p.2

theorem Lam_Ex {k : Γ.ι} (hk : 0 < Γ.τ k) (u : ℝ) :
    Γ.Lam m k u = (Γ.Ex m k 0 - Γ.Ex m k u) * ((1 / Γ.τ k : ℝ) : ℂ) := by
  have e : ∀ p : X × ℝ, Γ.c k p.1 * ((Fr (Γ.τ k) |u - p.2| - Fr (Γ.τ k) |p.2| : ℝ) : ℂ) =
      (Γ.c k p.1 * (Real.exp (-(Γ.τ k * |0 - p.2|)) : ℂ) -
        Γ.c k p.1 * (Real.exp (-(Γ.τ k * |u - p.2|)) : ℂ)) * ((1 / Γ.τ k : ℝ) : ℂ) := by
    intro p
    have h1 : Fr (Γ.τ k) |u - p.2| - Fr (Γ.τ k) |p.2| =
        (Real.exp (-(Γ.τ k * |0 - p.2|)) - Real.exp (-(Γ.τ k * |u - p.2|))) * (1 / Γ.τ k) := by
      rw [Fr_pos hk, Fr_pos hk, zero_sub, abs_neg]; ring
    rw [h1, Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  have h2 := integral_sub (Γ.Ex_int m k 0) (Γ.Ex_int m k u)
  unfold Lam
  rw [funext e, integral_mul_const, h2]
  rfl

theorem exp_tendsto {k : Γ.ι} (hk : 0 < Γ.τ k) (v : ℝ) :
    Tendsto (fun u : ℝ => Real.exp (-(Γ.τ k * |u - v|))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => |u - v|) atTop atTop :=
    tendsto_abs_atTop_atTop.comp (tendsto_atTop_add_const_right _ (-v) tendsto_id)
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (h1.const_mul_atTop hk))

theorem Ex_norm_le (k : Γ.ι) (u : ℝ) :
    ‖Γ.Ex m k u‖ ≤ ∫ p, Real.exp (-(Γ.τ k * |u - p.2|)) ∂m := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  exact integral_congr_ae (Eventually.of_forall fun p => Γ.norm_Ex k u p)

theorem Ex_tendsto {k : Γ.ι} (hk : 0 < Γ.τ k) : Tendsto (Γ.Ex m k) atTop (𝓝 0) := by
  have h2 : Tendsto (fun u : ℝ => ∫ p : X × ℝ, Real.exp (-(Γ.τ k * |u - p.2|)) ∂m) atTop
      (𝓝 (∫ _ : X × ℝ, (0:ℝ) ∂m)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ)) ?_ ?_
      (integrable_const _) (Eventually.of_forall fun p => Γ.exp_tendsto hk p.2)
    · exact Eventually.of_forall fun u => Continuous.aestronglyMeasurable (by fun_prop)
    · refine Eventually.of_forall fun u => Eventually.of_forall fun p => ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Γ.exp_le k u p.2
  rw [integral_zero] at h2
  exact squeeze_zero_norm (fun u => Γ.Ex_norm_le m k u) h2

/-- ∫ e^{iqu} (∫ c_k e^{-|k||u-v|} dm) du = 2|k|/(k²+q²) ∫ c_k(x) e^{iqv} dm. -/
theorem transform_Ex {k : Γ.ι} (hk : 0 < Γ.τ k) (q : ℝ) :
    ∫ u : ℝ, Complex.exp (q * u * Complex.I) * Γ.Ex m k u =
      ((2 * Γ.τ k / (Γ.τ k ^ 2 + q^2) : ℝ) : ℂ) * ∫ p, Γ.wave k q p ∂m := by
  have h1 := Γ.cont k
  set f : ℝ → X × ℝ → ℂ := fun u p => Complex.exp (q * u * Complex.I) *
    (Γ.c k p.1 * (Real.exp (-(Γ.τ k * |u - p.2|)) : ℂ)) with hf
  have hn : ∀ u p, ‖f u p‖ = Real.exp (-(Γ.τ k * |u - p.2|)) := fun u p => by
    rw [hf]
    change ‖Complex.exp (q * u * Complex.I) * _‖ = _
    rw [norm_mul, Γ.norm_Ex, show (q * u * Complex.I : ℂ) = ((q * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hcont : Continuous (Function.uncurry f) := by
    simp only [hf, Function.uncurry_def]
    fun_prop
  have hin : ∀ p : X × ℝ, ∫ u, f u p = ((2 * Γ.τ k / (Γ.τ k ^ 2 + q^2) : ℝ) : ℂ) * Γ.wave k q p := by
    intro p
    have h2 := (laplace_shift hk q p.2).2
    have e : (fun u => f u p) = fun u : ℝ => Γ.c k p.1 *
        (Complex.exp (q * u * Complex.I) * (Real.exp (-(Γ.τ k * |u - p.2|)) : ℂ)) := by
      funext u; rw [hf]; ring
    rw [e, integral_const_mul, h2]
    unfold wave
    ring
  have hprod : Integrable (Function.uncurry f) ((volume : Measure ℝ).prod m) := by
    refine (integrable_prod_iff' hcont.aestronglyMeasurable).2 ⟨Eventually.of_forall fun p => ?_, ?_⟩
    · have h2 := ((laplace_shift hk q p.2).1).const_mul (Γ.c k p.1)
      refine h2.congr (Eventually.of_forall fun u => ?_)
      change _ = f u p
      rw [hf]; ring
    · have e : (fun p : X × ℝ => ∫ u, ‖Function.uncurry f (u, p)‖) =
          fun _ => ∫ u, Real.exp (-(Γ.τ k * |u|)) := by
        funext p
        simp only [Function.uncurry_apply_pair, hn]
        exact integral_sub_right_eq_self (fun u => Real.exp (-(Γ.τ k * |u|))) p.2
      rw [e]
      exact integrable_const _
  have hswap := integral_integral_swap hprod
  have e1 : (fun u => ∫ p, f u p ∂m) = fun u : ℝ => Complex.exp (q * u * Complex.I) * Γ.Ex m k u := by
    funext u
    rw [hf]
    exact integral_const_mul _ _
  rw [e1] at hswap
  rw [hswap]
  simp only [hin]
  exact integral_const_mul _ _

end Chars

/-- |w+h| + |w-h| - 2|w| = 2(h-|w|)₊. -/
theorem tent (w : ℝ) {h : ℝ} (hh : 0 ≤ h) : |w + h| + |w - h| - 2 * |w| = 2 * max (h - |w|) 0 := by
  rcases abs_cases (w + h) with h1 | h1 <;> rcases abs_cases (w - h) with h2 | h2 <;>
    rcases abs_cases w with h3 | h3 <;> rcases max_cases (h - |w|) 0 with h4 | h4 <;> linarith

section Tent
variable (m m' : Measure (X × ℝ)) [IsFiniteMeasure m] [IsFiniteMeasure m']

/-- ∫ (h - |a - v|)₊ dm(x',v). -/
def tentI (h a : ℝ) : ℝ := ∫ p, max (h - |a - p.2|) 0 ∂m

theorem tent_int (h a : ℝ) : Integrable (fun p : X × ℝ => max (h - |a - p.2|) 0) m := by
  refine (integrable_const |h|).mono' (by fun_prop) (Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le ((sub_le_self _ (abs_nonneg _)).trans (le_abs_self h)) (abs_nonneg h)

theorem tentI_tendsto (h : ℝ) : Tendsto (tentI m h) atTop (𝓝 0) := by
  have h2 : Tendsto (fun a : ℝ => ∫ p : X × ℝ, max (h - |a - p.2|) 0 ∂m) atTop
      (𝓝 (∫ _ : X × ℝ, (0:ℝ) ∂m)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => |h|) ?_ ?_
      (integrable_const _) (Eventually.of_forall fun p => ?_)
    · exact Eventually.of_forall fun u => Continuous.aestronglyMeasurable (by fun_prop)
    · refine Eventually.of_forall fun u => Eventually.of_forall fun p => ?_
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le ((sub_le_self _ (abs_nonneg _)).trans (le_abs_self h)) (abs_nonneg h)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (p.2 + h)] with a ha
      refine (max_eq_right ?_).symm
      have := le_abs_self (a - p.2)
      linarith
  rwa [integral_zero] at h2

theorem Chars.Lam_tent (Γ : Chars X μ) {h : ℝ} (hh : 0 ≤ h) (a : ℝ) :
    Γ.Lam m 0 (a + h) + Γ.Lam m 0 (a - h) - 2 * Γ.Lam m 0 a = ((2 * tentI m h a : ℝ) : ℂ) := by
  have hi : ∀ u : ℝ, Integrable (fun p : X × ℝ => |u - p.2| - |p.2|) m := by
    intro u
    refine (integrable_const |u|).mono' (by fun_prop) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    have := abs_abs_sub_abs_le_abs_sub (u - p.2) (-p.2)
    rwa [abs_neg, sub_neg_eq_add, sub_add_cancel] at this
  have e : ∀ u : ℝ, Γ.Lam m 0 u = ((∫ p : X × ℝ, (|u - p.2| - |p.2|) ∂m : ℝ) : ℂ) := by
    intro u
    refine Eq.trans ?_ (integral_complex_ofReal (f := fun p : X × ℝ => |u - p.2| - |p.2|))
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change Γ.c 0 p.1 * ((Fr (Γ.τ 0) |u - p.2| - Fr (Γ.τ 0) |p.2| : ℝ) : ℂ) = ((|u - p.2| - |p.2| : ℝ) : ℂ)
    rw [Γ.c_zero, one_mul, Γ.τ_zero, Fr_zero, Fr_zero]
  have h1 : (∫ p : X × ℝ, (|a + h - p.2| - |p.2|) ∂m) + (∫ p : X × ℝ, (|a - h - p.2| - |p.2|) ∂m) -
      2 * (∫ p : X × ℝ, (|a - p.2| - |p.2|) ∂m) = 2 * tentI m h a := by
    unfold tentI
    have hs : Integrable (fun p : X × ℝ => (|a + h - p.2| - |p.2|) + (|a - h - p.2| - |p.2|)) m :=
      (hi _).add (hi _)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi _) (hi _),
      ← integral_sub hs ((hi a).const_mul 2)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    have h2 := tent (a - p.2) hh
    change (|a + h - p.2| - |p.2|) + (|a - h - p.2| - |p.2|) - 2 * (|a - p.2| - |p.2|) = 2 * max (h - |a - p.2|) 0
    rw [show a + h - p.2 = (a - p.2) + h by ring, show a - h - p.2 = (a - p.2) - h by ring]
    linarith
  rw [e, e, e, ← h1]
  push_cast
  ring

theorem tentI_limit {x y : ℝ} (hxy : x ≤ y) :
    Tendsto (fun n : ℕ => (tentI m ((y-x)/2 + 1/((n:ℝ)+1)) ((x+y)/2) - tentI m ((y-x)/2) ((x+y)/2)) *
      ((n:ℝ)+1)) atTop (𝓝 (m.real (Prod.snd ⁻¹' Icc x y))) := by
  have hS : MeasurableSet (Prod.snd ⁻¹' Icc x y : Set (X × ℝ)) := measurable_snd measurableSet_Icc
  have e : ∀ n : ℕ, (tentI m ((y-x)/2 + 1/((n:ℝ)+1)) ((x+y)/2) - tentI m ((y-x)/2) ((x+y)/2)) * ((n:ℝ)+1) =
      ∫ p : X × ℝ, (max ((y-x)/2 + 1/((n:ℝ)+1) - |(x+y)/2 - p.2|) 0 -
        max ((y-x)/2 - |(x+y)/2 - p.2|) 0) * ((n:ℝ)+1) ∂m := by
    intro n
    rw [integral_mul_const, integral_sub (tent_int m _ _) (tent_int m _ _)]
    rfl
  have e2 : m.real (Prod.snd ⁻¹' Icc x y) = ∫ p, (Prod.snd ⁻¹' Icc x y : Set (X × ℝ)).indicator (fun _ => (1:ℝ)) p ∂m := by
    rw [integral_indicator hS]; simp
  rw [e2, funext e]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ)) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun n => Continuous.aestronglyMeasurable (by fun_prop)
  · refine Eventually.of_forall fun n => Eventually.of_forall fun p => ?_
    have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
    have hn' : 0 < 1 / ((n:ℝ)+1) := by positivity
    have h1 : max ((y-x)/2 - |(x+y)/2 - p.2|) 0 ≤ max ((y-x)/2 + 1/((n:ℝ)+1) - |(x+y)/2 - p.2|) 0 :=
      max_le_max (by linarith) le_rfl
    have h2 : max ((y-x)/2 + 1/((n:ℝ)+1) - |(x+y)/2 - p.2|) 0 ≤
        max ((y-x)/2 - |(x+y)/2 - p.2|) 0 + 1/((n:ℝ)+1) :=
      max_le (by linarith [le_max_left ((y-x)/2 - |(x+y)/2 - p.2|) 0])
        (by linarith [le_max_right ((y-x)/2 - |(x+y)/2 - p.2|) 0])
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith) hn.le)]
    calc _ ≤ 1/((n:ℝ)+1) * ((n:ℝ)+1) := mul_le_mul_of_nonneg_right (by linarith) hn.le
      _ = 1 := by field_simp
  · refine Eventually.of_forall fun p => ?_
    by_cases hp : p.2 ∈ Icc x y
    · have h1 : |(x+y)/2 - p.2| ≤ (y-x)/2 := by
        rw [abs_le]; exact ⟨by linarith [hp.2], by linarith [hp.1]⟩
      rw [indicator_of_mem (show p ∈ Prod.snd ⁻¹' Icc x y from hp)]
      refine tendsto_const_nhds.congr fun n => ?_
      have hn' : 0 < 1 / ((n:ℝ)+1) := by positivity
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      field_simp
      ring
    · have h1 : (y-x)/2 < |(x+y)/2 - p.2| := by
        by_contra hc
        rw [not_lt, abs_le] at hc
        exact hp ⟨by linarith [hc.2], by linarith [hc.1]⟩
      rw [indicator_of_notMem (show p ∉ Prod.snd ⁻¹' Icc x y from hp)]
      refine tendsto_const_nhds.congr' ?_
      have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (sub_pos.2 h1)
      filter_upwards [h2] with n hn
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      ring

variable {m m'} in
/-- Two measures with the same tent integrals have the same marginals in height. -/
theorem marginal_eq (hT : ∀ h, 0 ≤ h → ∀ a, tentI m h a = tentI m' h a) :
    m.map Prod.snd = m'.map Prod.snd := by
  refine Measure.ext_of_Icc _ _ fun x y hxy => ?_
  rw [Measure.map_apply measurable_snd measurableSet_Icc, Measure.map_apply measurable_snd measurableSet_Icc]
  have h1 := tentI_limit m hxy
  have h2 := tentI_limit m' hxy
  have e : ∀ n : ℕ, tentI m ((y-x)/2 + 1/((n:ℝ)+1)) ((x+y)/2) = tentI m' ((y-x)/2 + 1/((n:ℝ)+1)) ((x+y)/2) :=
    fun n => hT _ (by have : 0 < 1 / ((n:ℝ)+1) := by positivity
                      linarith) _
  simp only [e, hT ((y-x)/2) (by linarith)] at h1
  exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1
    (tendsto_nhds_unique h1 h2)

end Tent

namespace Chars
variable (Γ : Chars X μ) {m m' : Measure (X × ℝ)} [IsFiniteMeasure m] [IsFiniteMeasure m']

/-- Finite measures on X × ℝ, invariant under v ↦ -v, are determined by the differences
Λ_k(nt+y) - Λ_k(nt-y), n ≥ 1 and 0 ≤ y ≤ t. -/
theorem ext_of_reflect [PolishSpace X] {t : ℝ} (ht : 0 < t)
    (hs : m.map (fun p : X × ℝ => (p.1, -p.2)) = m)
    (hs' : m'.map (fun p : X × ℝ => (p.1, -p.2)) = m')
    (h : ∀ k, ∀ n : ℕ, 1 ≤ n → ∀ y ∈ Icc (0:ℝ) t,
      Γ.Lam m k (n * t + y) - Γ.Lam m k (n * t - y) = Γ.Lam m' k (n * t + y) - Γ.Lam m' k (n * t - y)) :
    m = m' := by
  have per : ∀ k u, Γ.Lam m k (u + 2 * t) - Γ.Lam m' k (u + 2 * t) = Γ.Lam m k u - Γ.Lam m' k u := by
    intro k u
    refine periodic_of_reflect (g := fun u => Γ.Lam m k u - Γ.Lam m' k u) ht (fun u => ?_)
      (fun n hn y hy => ?_) u
    · change Γ.Lam m k (-u) - Γ.Lam m' k (-u) = _
      rw [Γ.Lam_even hs, Γ.Lam_even hs']
    · change Γ.Lam m k _ - Γ.Lam m' k _ = Γ.Lam m k _ - Γ.Lam m' k _
      linear_combination h k n hn y hy
  refine Γ.ext_measure fun k q => ?_
  by_cases hk : k = 0
  · subst hk
    have hT : ∀ h, 0 ≤ h → ∀ a, tentI m h a = tentI m' h a := by
      intro h hh a
      have h1 := zero_of_periodic (g := fun a => ((2 * tentI m h a : ℝ) : ℂ) - ((2 * tentI m' h a : ℝ) : ℂ)) ht
        (fun u => by
          change ((2 * tentI m h (u + 2*t) : ℝ) : ℂ) - ((2 * tentI m' h (u + 2*t) : ℝ) : ℂ) =
            ((2 * tentI m h u : ℝ) : ℂ) - ((2 * tentI m' h u : ℝ) : ℂ)
          rw [← Γ.Lam_tent m hh, ← Γ.Lam_tent m' hh, ← Γ.Lam_tent m hh, ← Γ.Lam_tent m' hh]
          have p1 := per 0 (u + h)
          have p2 := per 0 (u - h)
          have p3 := per 0 u
          rw [show u + h + 2 * t = u + 2 * t + h by ring] at p1
          rw [show u - h + 2 * t = u + 2 * t - h by ring] at p2
          linear_combination p1 + p2 - 2 * p3)
        (by
          have l1 := ((tentI_tendsto m h).const_mul 2).sub ((tentI_tendsto m' h).const_mul 2)
          rw [mul_zero, sub_zero] at l1
          have l2 := (Complex.continuous_ofReal.tendsto 0).comp l1
          rw [Complex.ofReal_zero] at l2
          refine l2.congr fun a => ?_
          change ((2 * tentI m h a - 2 * tentI m' h a : ℝ) : ℂ) = _
          push_cast; ring) a
      have h2 : ((2 * tentI m h a : ℝ) : ℂ) = ((2 * tentI m' h a : ℝ) : ℂ) := sub_eq_zero.1 h1
      have h3 := Complex.ofReal_injective h2
      linarith
    have hm := marginal_eq hT
    have e : ∀ (m : Measure (X × ℝ)), ∫ p, Γ.wave 0 q p ∂m =
        ∫ v : ℝ, Complex.exp (q * v * Complex.I) ∂(m.map Prod.snd) := by
      intro m
      rw [integral_map measurable_snd.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      change Γ.c 0 p.1 * _ = _
      rw [Γ.c_zero, one_mul]
    rw [e, e, hm]
  · have hk' := Γ.τ_pos k hk
    have h0 : ((1 / Γ.τ k : ℝ) : ℂ) ≠ 0 := by
      have : 1 / Γ.τ k ≠ 0 := (one_div_pos.2 hk').ne'
      exact_mod_cast this
    have hE : ∀ u, Γ.Ex m k u - Γ.Ex m' k u = 0 := by
      refine zero_of_periodic (g := fun u => Γ.Ex m k u - Γ.Ex m' k u) ht (fun u => ?_) ?_
      · have p1 := per k u
        simp only [Γ.Lam_Ex _ hk'] at p1
        refine mul_right_cancel₀ h0 ?_
        change (Γ.Ex m k (u + 2*t) - Γ.Ex m' k (u + 2*t)) * _ = (Γ.Ex m k u - Γ.Ex m' k u) * _
        linear_combination -p1
      · have := (Γ.Ex_tendsto m hk').sub (Γ.Ex_tendsto m' hk')
        rwa [sub_zero] at this
    have h1 := Γ.transform_Ex m hk' q
    have h2 := Γ.transform_Ex m' hk' q
    simp only [fun u => sub_eq_zero.1 (hE u)] at h1
    have h3 : ((2 * Γ.τ k / (Γ.τ k ^ 2 + q^2) : ℝ) : ℂ) ≠ 0 := by
      have : 2 * Γ.τ k / (Γ.τ k ^ 2 + q^2) ≠ 0 := by positivity
      exact_mod_cast this
    exact mul_left_cancel₀ h3 (h1.symm.trans h2)

end Chars
#print axioms Chars.ext_of_reflect
end XXZ.AnnalsGibbs.TBA.Axis
