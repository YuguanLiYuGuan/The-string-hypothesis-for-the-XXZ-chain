import AnnalsGibbs.ClaudeTBASrcP
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
Complex analysis in one variable for Lemma 6.4 in the easy plane (13c_distinct.tex).

1. The exponential E = e^G of a germ G with a simple pole at zero satisfies no relation c₀ + c₁E + c₂E² = 0 with
   coefficients meromorphic at zero, except the trivial one: on the ray where G tends to +∞ it beats every power.
   For the quotient of two linear polynomials in E this gives the vanishing of a Wronskian.
2. The zeros of w ↦ φ(w + c), φ(w) = sinh(w/2), form closed countable sets without accumulation points.  Their complements
   are connected, so that identities between holomorphic functions extend from any small punctured disc.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Imp
open Raw (phiH)

/-! ### Germs that are small along a ray -/

/-- c(tr) tends to zero faster than every power of t as t ↓ 0. -/
def RaySmall (r : ℂ) (c : ℂ → ℂ) : Prop :=
  ∀ n : ℕ, Tendsto (fun t : ℝ => ‖c (t * r)‖ / t ^ n) (𝓝[>] 0) (𝓝 0)

theorem ray_tendsto {r : ℂ} (hr : r ≠ 0) : Tendsto (fun t : ℝ => (t * r : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Continuous fun t : ℝ => (t * r : ℂ) := by fun_prop
    have h1 := h.tendsto 0
    rw [Complex.ofReal_zero, zero_mul] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt ht)) hr

variable {r : ℂ} {c c' : ℂ → ℂ}

theorem RaySmall.of_le {B : ℝ} (h : RaySmall r c) (hB : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖c' (t * r)‖ ≤ B * ‖c (t * r)‖) :
    RaySmall r c' := fun n => by
  have h1 := (h n).const_mul B
  rw [mul_zero] at h1
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_nonneg (norm_nonneg _) (pow_nonneg (le_of_lt ht) n)
  · filter_upwards [self_mem_nhdsWithin, hB] with t ht h2
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h2 (pow_nonneg (le_of_lt ht) n)

theorem RaySmall.add (h : RaySmall r c) (h' : RaySmall r c') : RaySmall r (fun δ => c δ + c' δ) := fun n => by
  have h1 := (h n).add (h' n)
  rw [add_zero] at h1
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_nonneg (norm_nonneg _) (pow_nonneg (le_of_lt ht) n)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← add_div]
    exact div_le_div_of_nonneg_right (norm_add_le _ _) (pow_nonneg (le_of_lt ht) n)

theorem RaySmall.congr (hr : r ≠ 0) (h : RaySmall r c) (hc : ∀ᶠ δ in 𝓝[≠] 0, c' δ = c δ) : RaySmall r c' :=
  h.of_le (B := 1) (by filter_upwards [(ray_tendsto hr).eventually hc] with t ht; rw [ht, one_mul])

/-- A germ that is meromorphic at zero and small along a ray vanishes. -/
theorem RaySmall.eq_zero (hr : r ≠ 0) (hc : MeromorphicAt c 0) (h : RaySmall r c) : ∀ᶠ δ in 𝓝[≠] 0, c δ = 0 := by
  rcases hc.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · exact h0
  exfalso
  obtain ⟨N, ha⟩ := hc
  have hne : ¬ ∀ᶠ δ in 𝓝 (0:ℂ), (δ - 0) ^ N • c δ = 0 := fun h1 => by
    obtain ⟨δ, h2, h3, h4⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and (h0.and self_mem_nhdsWithin)).exists
    rw [sub_zero] at h2
    exact (smul_ne_zero (pow_ne_zero N h4) h3) h2
  obtain ⟨m, a, ha1, ha2, ha3⟩ := ha.exists_eventuallyEq_pow_smul_ne_zero_iff.2 hne
  have hray := ray_tendsto hr
  have h1 : Tendsto (fun t : ℝ => ‖a (t * r)‖ * ‖r‖ ^ m) (𝓝[>] 0) (𝓝 (‖a 0‖ * ‖r‖ ^ m)) :=
    ((ha1.continuousAt.tendsto.comp (tendsto_nhds_of_tendsto_nhdsWithin hray)).norm).mul_const _
  have h2 : Tendsto (fun t : ℝ => ‖c (t * r)‖ / t ^ m * (t ^ N * ‖r‖ ^ N)) (𝓝[>] 0) (𝓝 (0 * (0 ^ N * ‖r‖ ^ N))) :=
    (h m).mul ((((continuous_pow N).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds).mul_const _)
  have h3 : (fun t : ℝ => ‖c (t * r)‖ / t ^ m * (t ^ N * ‖r‖ ^ N)) =ᶠ[𝓝[>] 0] fun t : ℝ => ‖a (t * r)‖ * ‖r‖ ^ m := by
    filter_upwards [self_mem_nhdsWithin, (tendsto_nhds_of_tendsto_nhdsWithin hray).eventually ha3] with t ht h4
    have ht' : 0 < t := ht
    have h5 := congrArg norm h4
    simp only [sub_zero, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht'.le, mul_pow] at h5
    rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero m ht'.ne')]
    linear_combination h5
  have h4 := tendsto_nhds_unique h1 (h2.congr' h3)
  rw [zero_mul] at h4
  exact mul_ne_zero (norm_ne_zero_iff.2 ha2) (pow_ne_zero m (norm_ne_zero_iff.2 hr)) h4

/-- If Re G(tr) ≥ 1/(2t) then e^{-G} makes every meromorphic germ small along the ray. -/
theorem raySmall_exp (hr : r ≠ 0) {G : ℂ → ℂ} (hG : ∀ᶠ t : ℝ in 𝓝[>] 0, 1 / (2 * t) ≤ (G (t * r)).re)
    (hc : MeromorphicAt c 0) : RaySmall r (fun δ => c δ * Complex.exp (-G δ)) := fun n => by
  obtain ⟨N, ha⟩ := hc
  have hray := ray_tendsto hr
  have hb : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖(t * r - 0 : ℂ) ^ N • c (t * r)‖ < ‖((0:ℂ) - 0) ^ N • c 0‖ + 1 :=
    (ha.continuousAt.norm.tendsto.comp (tendsto_nhds_of_tendsto_nhdsWithin hray)).eventually
      (Iio_mem_nhds (lt_add_one _))
  set C := ‖((0:ℂ) - 0) ^ N • c 0‖ + 1
  have hC : 0 < C := by positivity
  have hrn : 0 < ‖r‖ := norm_pos_iff.2 hr
  -- the majorant t^{-(N+n)} e^{-1/(2t)}
  have h1 : Tendsto (fun t : ℝ => C / ‖r‖ ^ N * 2 ^ (N + n) * ((2 * t)⁻¹ ^ (N + n) * Real.exp (-(2 * t)⁻¹))) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ => (2 * t)⁻¹) (𝓝[>] 0) atTop := by
      have h3 : Tendsto (fun t : ℝ => 2⁻¹ * t⁻¹) (𝓝[>] 0) atTop :=
        tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num)
      refine h3.congr fun t => ?_
      rw [mul_inv]
    have h3 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (N + n)).comp h2).const_mul (C / ‖r‖ ^ N * 2 ^ (N + n))
    rw [mul_zero] at h3
    exact h3
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_nonneg (norm_nonneg _) (pow_nonneg (le_of_lt ht) n)
  · filter_upwards [self_mem_nhdsWithin, hb, hG] with t ht h2 h3
    have ht' : 0 < t := ht
    have h4 : ‖c (t * r)‖ ≤ C / (t ^ N * ‖r‖ ^ N) := by
      rw [le_div_iff₀ (by positivity)]
      simp only [sub_zero, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht'.le, mul_pow] at h2
      linarith
    have h5 : ‖Complex.exp (-G (t * r))‖ ≤ Real.exp (-(2 * t)⁻¹) := by
      rw [Complex.norm_exp, Complex.neg_re]
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rwa [← one_div]
    rw [norm_mul, div_le_iff₀ (by positivity)]
    refine (mul_le_mul h4 h5 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [inv_pow, mul_pow, pow_add t, pow_add (2:ℝ)]
    field_simp

/-! ### Transcendence -/

/-- E satisfies no polynomial relation of degree at most two over the germs meromorphic at zero, except the trivial one. -/
def Transc (E : ℂ → ℂ) : Prop :=
  ∀ c₀ c₁ c₂ : ℂ → ℂ, MeromorphicAt c₀ 0 → MeromorphicAt c₁ 0 → MeromorphicAt c₂ 0 →
    (∀ᶠ δ in 𝓝[≠] 0, c₀ δ + c₁ δ * E δ + c₂ δ * E δ ^ 2 = 0) → ∀ᶠ δ in 𝓝[≠] 0, c₀ δ = 0 ∧ c₁ δ = 0 ∧ c₂ δ = 0

/-- If δ G(δ) → r ≠ 0 as δ → 0, then E = e^G satisfies no such relation.  The paper states this for every degree; degree two is
what is used. -/
theorem transc_exp (hr : r ≠ 0) {G : ℂ → ℂ} (hG : Tendsto (fun δ => δ * G δ) (𝓝[≠] 0) (𝓝 r)) :
    Transc (fun δ => Complex.exp (G δ)) := by
  have hR : ∀ᶠ t : ℝ in 𝓝[>] 0, 1 / (2 * t) ≤ (G (t * r)).re := by
    have h1 : Tendsto (fun t : ℝ => ((t * r * G (t * r)) / r).re) (𝓝[>] 0) (𝓝 1) := by
      have h2 := (Complex.continuous_re.tendsto _).comp ((hG.comp (ray_tendsto hr)).div_const r)
      rw [div_self hr, Complex.one_re] at h2
      exact h2
    filter_upwards [self_mem_nhdsWithin, h1.eventually (Ioi_mem_nhds (by norm_num : (1/2 : ℝ) < 1))] with t ht h2
    have ht' : 0 < t := ht
    have h3 : (t * r * G (t * r)) / r = t * G (t * r) := by field_simp
    rw [h3, Complex.re_ofReal_mul] at h2
    rw [div_le_iff₀ (by positivity)]
    have h4 : 1 / 2 < t * (G (t * r)).re := h2
    linarith
  intro c₀ c₁ c₂ h0 h1 h2 h
  have hE : ∀ δ, Complex.exp (G δ) * Complex.exp (-G δ) = 1 := fun δ => by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have small : ∀ {c : ℂ → ℂ}, RaySmall r c → RaySmall r (fun δ => c δ * Complex.exp (-G δ)) := fun {c} hc =>
    hc.of_le (B := 1) (by
      filter_upwards [self_mem_nhdsWithin, hR] with t ht h3
      have ht' : 0 < t := ht
      rw [norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Complex.norm_exp, Complex.neg_re]
      refine Real.exp_le_one_iff.2 (neg_nonpos.2 (le_trans ?_ h3))
      positivity)
  have s0 := raySmall_exp hr hR h0.neg
  have s1 := raySmall_exp hr hR h1.neg
  -- the leading coefficient
  have z2 : ∀ᶠ δ in 𝓝[≠] 0, c₂ δ = 0 := by
    refine RaySmall.eq_zero hr h2 (((small s0).add s1).congr hr ?_)
    filter_upwards [h] with δ h3
    have h4 := hE δ
    simp only [Pi.neg_apply]
    linear_combination (Complex.exp (-G δ)) ^ 2 * h3 -
      (c₁ δ * Complex.exp (-G δ) + c₂ δ * (Complex.exp (G δ) * Complex.exp (-G δ) + 1)) * h4
  have z1 : ∀ᶠ δ in 𝓝[≠] 0, c₁ δ = 0 := by
    refine RaySmall.eq_zero hr h1 (s0.congr hr ?_)
    filter_upwards [h, z2] with δ h3 h4
    have h5 := hE δ
    rw [h4] at h3
    simp only [Pi.neg_apply]
    linear_combination Complex.exp (-G δ) * h3 - c₁ δ * h5
  filter_upwards [h, z1, z2] with δ h3 h4 h5
  refine ⟨?_, h4, h5⟩
  rw [h4, h5] at h3
  linear_combination h3

/-- Let x = pE + q, y = rE + s and x' = p'E + q', y' = r'E + s'.  If x'y - xy' = Kxy with meromorphic coefficients, then
(ps - qr)(p'q - pq') = 0. -/
theorem Transc.wronskian {E : ℂ → ℂ} (hE : Transc E) {p q p' q' a s a' s' K : ℂ → ℂ} (hp : MeromorphicAt p 0)
    (hq : MeromorphicAt q 0) (hp' : MeromorphicAt p' 0) (hq' : MeromorphicAt q' 0) (ha : MeromorphicAt a 0)
    (hs : MeromorphicAt s 0) (ha' : MeromorphicAt a' 0) (hs' : MeromorphicAt s' 0) (hK : MeromorphicAt K 0)
    (h : ∀ᶠ δ in 𝓝[≠] 0, (p' δ * E δ + q' δ) * (a δ * E δ + s δ) - (p δ * E δ + q δ) * (a' δ * E δ + s' δ) =
      K δ * ((p δ * E δ + q δ) * (a δ * E δ + s δ))) :
    ∀ᶠ δ in 𝓝[≠] 0, (p δ * s δ - q δ * a δ) * (p' δ * q δ - p δ * q' δ) = 0 := by
  have h1 := hE (fun δ => q' δ * s δ - q δ * s' δ - K δ * (q δ * s δ))
    (fun δ => p' δ * s δ + q' δ * a δ - p δ * s' δ - q δ * a' δ - K δ * (p δ * s δ + q δ * a δ))
    (fun δ => p' δ * a δ - p δ * a' δ - K δ * (p δ * a δ)) (by fun_prop) (by fun_prop) (by fun_prop)
    (h.mono fun δ h2 => by linear_combination h2)
  filter_upwards [h1] with δ h2
  obtain ⟨h3, h4, h5⟩ := h2
  linear_combination (-(q δ ^ 2)) * h5 + p δ * q δ * h4 - p δ ^ 2 * h3

/-! ### Continuation in the complement of a thin set -/

/-- A closed countable set without accumulation points. -/
structure Thin (S : Set ℂ) : Prop where
  closed : IsClosed S
  countable : S.Countable
  iso : ∀ s, ∀ᶠ δ in 𝓝[≠] s, δ ∉ S

theorem thin_empty : Thin ∅ := ⟨isClosed_empty, countable_empty, fun _ => Eventually.of_forall fun _ => notMem_empty _⟩

theorem Thin.union {S S' : Set ℂ} (h : Thin S) (h' : Thin S') : Thin (S ∪ S') :=
  ⟨h.closed.union h'.closed, h.countable.union h'.countable, fun s =>
    ((h.iso s).and (h'.iso s)).mono fun _ hδ => fun h1 => h1.elim hδ.1 hδ.2⟩

theorem hasDerivAt_phiH (w : ℂ) : HasDerivAt phiH (Complex.cosh (w / 2) / 2) w := by
  have h : HasDerivAt phiH (Complex.cosh (w / 2) * (1 / 2)) w := ((hasDerivAt_id w).div_const 2).csinh
  rwa [mul_one_div] at h

theorem differentiable_phiH : Differentiable ℂ phiH := fun w => (hasDerivAt_phiH w).differentiableAt

theorem phiH_neg (w : ℂ) : phiH (-w) = -phiH w := by unfold phiH; rw [neg_div, Complex.sinh_neg]

/-- The zeros of φ are simple. -/
theorem deriv_phiH_ne {w : ℂ} (h : phiH w = 0) : deriv phiH w ≠ 0 := by
  rw [(hasDerivAt_phiH w).deriv]
  have h1 := Complex.cosh_sq (w / 2)
  have h2 : Complex.sinh (w / 2) = 0 := h
  rw [h2] at h1
  intro h3
  have h4 : Complex.cosh (w / 2) = 0 := by simpa using h3
  rw [h4] at h1
  norm_num at h1

theorem phiH_eq_zero {w : ℂ} (h : phiH w = 0) : ∃ m : ℤ, w = m * (2 * π * Complex.I) := by
  obtain ⟨m, h1, h2⟩ := Plane.Src.phiH_zero h
  refine ⟨m, Complex.ext ?_ ?_⟩
  · rw [h1]; simp
  · rw [h2]; simp; ring

/-- The zeros of w ↦ φ(w + c) form a thin set. -/
theorem thin_phiH (c : ℂ) : Thin {δ | phiH (δ + c) = 0} := by
  have hc : Continuous fun δ : ℂ => phiH (δ + c) := differentiable_phiH.continuous.comp (by fun_prop)
  refine ⟨isClosed_eq hc continuous_const, ?_, fun s => ?_⟩
  · refine (countable_range fun m : ℤ => (m * (2 * π * Complex.I) - c : ℂ)).mono fun δ hδ => ?_
    obtain ⟨m, hm⟩ := phiH_eq_zero hδ
    exact ⟨m, sub_eq_iff_eq_add.2 hm.symm⟩
  · change ∀ᶠ δ in 𝓝[≠] s, phiH (δ + c) ≠ 0
    by_cases h : phiH (s + c) = 0
    · have h1 : HasDerivAt (fun δ => phiH (δ + c)) (deriv phiH (s + c)) s :=
        (differentiable_phiH (s + c)).hasDerivAt.comp_add_const s c
      exact h1.eventually_ne (deriv_phiH_ne h)
    · exact (hc.continuousAt.eventually_ne h).filter_mono nhdsWithin_le_nhds

/-- A function that is holomorphic in the complement of a thin set and has zeros accumulating at a point of this
complement vanishes there. -/
theorem Thin.eq_zero {S : Set ℂ} (hS : Thin S) {f : ℂ → ℂ} (hf : ∀ δ, δ ∉ S → DifferentiableAt ℂ f δ) {s : ℂ}
    (hs : s ∉ S) (h : ∃ᶠ δ in 𝓝[≠] s, f δ = 0) {δ : ℂ} (hδ : δ ∉ S) : f δ = 0 := by
  have ho : IsOpen Sᶜ := hS.closed.isOpen_compl
  have ha : AnalyticOnNhd ℂ f Sᶜ :=
    DifferentiableOn.analyticOnNhd (fun x hx => (hf x hx).differentiableWithinAt) ho
  have hc : IsPreconnected Sᶜ :=
    (hS.countable.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  exact ha.eqOn_zero_of_preconnected_of_frequently_eq_zero hc hs h hδ

/-- The same if the function vanishes in a punctured neighbourhood of an arbitrary point. -/
theorem Thin.eq_zero_of_near {S : Set ℂ} (hS : Thin S) {f : ℂ → ℂ} (hf : ∀ δ, δ ∉ S → DifferentiableAt ℂ f δ) {s : ℂ}
    (h : ∀ᶠ δ in 𝓝[≠] s, f δ = 0) {δ : ℂ} (hδ : δ ∉ S) : f δ = 0 := by
  obtain ⟨y, h1, h2, h3⟩ := ((eventually_eventually_nhdsWithin.2 h).and ((hS.iso s).and self_mem_nhdsWithin)).exists
  rw [isOpen_compl_singleton.nhdsWithin_eq h3] at h1
  exact hS.eq_zero hf h2 (h1.filter_mono nhdsWithin_le_nhds).frequently hδ

#print axioms transc_exp
#print axioms Transc.wronskian
#print axioms Thin.eq_zero_of_near
end XXZ.AnnalsGibbs.TBA.Imp
end
