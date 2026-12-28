import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
A sequence of functions F_n with |F_n - np| ≤ C near z₀ and third derivatives of order n.

Then p is twice differentiable near z₀, F_n''/n → p'' (`second_deriv`, `second_seq`), p'' is continuous at z₀
(`second_cont`), and √n|F_n'/n - p'| ≤ 3Cn^{-1/8} (`first_rate`).  Hence, for z_n → z₀ and every t,
F_n(z_n+t/√n) - F_n(z_n) - t√n p'(z_n) → p''(z₀)t²/2 (`exponent_limit`).  The proof compares F_n and np at the points w and w±σ
and uses Taylor's formula for F_n.
-/

set_option autoImplicit false

noncomputable section
open Filter
open scoped Topology

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps

theorem mean_ineq {f f' : ℝ → ℝ} {B σ : ℝ} (hf : ∀ s, |s| ≤ |σ| → HasDerivAt f (f' s) s) (hB : ∀ s, |s| ≤ |σ| → |f' s| ≤ B) :
    |f σ - f 0| ≤ B * |σ| := by
  have h := (convex_Icc (-|σ|) |σ|).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (C := B) (x := 0) (y := σ)
    (fun s hs => (hf s (abs_le.2 hs)).hasDerivWithinAt) (fun s hs => hB s (abs_le.2 hs))
    ⟨neg_nonpos.2 (abs_nonneg σ), abs_nonneg σ⟩ ⟨neg_abs_le σ, le_abs_self σ⟩
  simpa using h

theorem root_tendsto : Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt (Real.sqrt n))) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))

section Calculus
variable {F G V T : ℕ → ℝ → ℝ} {p : ℝ → ℝ} {C z₀ : ℝ} (h1 : ∀ n w, HasDerivAt (F n) (G n w) w)
  (h2 : ∀ n w, HasDerivAt (G n) (V n w) w) (h3 : ∀ n w, HasDerivAt (V n) (T n w) w) (hC : 0 ≤ C)
  (hT : ∀ n w, |w - z₀| ≤ 1 → |T n w| ≤ C*n) (hF : ∀ n, 0 < n → ∀ w, |w - z₀| ≤ 1 → |F n w - p w * n| ≤ C)
  (hp : Differentiable ℝ p)

section Taylor
include h1 h2 h3 hC hT

theorem taylor_bounds {w σ : ℝ} (hw : |w - z₀| ≤ 1/2) (hσ : |σ| ≤ 1/2) (n : ℕ) : |V n (w+σ) - V n w| ≤ C*n*|σ| ∧
    |G n (w+σ) - G n w - σ * V n w| ≤ C*n*|σ|^2 ∧
    |F n (w+σ) - F n w - σ * G n w - σ^2/2 * V n w| ≤ C*n*|σ|^3 := by
  have hB : ∀ s, |s| ≤ 1/2 → |w + s - z₀| ≤ 1 := fun s hs => by
    have h := abs_add_le (w - z₀) s
    rw [show w + s - z₀ = w - z₀ + s by ring]
    linarith
  have hn : (0:ℝ) ≤ C*n := mul_nonneg hC (Nat.cast_nonneg n)
  have a : ∀ s, |s| ≤ 1/2 → |V n (w+s) - V n w| ≤ C*n*|s| := fun s hs => by
    have h := mean_ineq (f := fun u => V n (w+u)) (f' := fun u => T n (w+u)) (B := C*n) (σ := s)
      (fun u _ => (h3 n (w+u)).comp_const_add w u) (fun u hu => hT n _ (hB u (hu.trans hs)))
    simpa using h
  have b : ∀ s, |s| ≤ 1/2 → |G n (w+s) - G n w - s * V n w| ≤ C*n*|s|^2 := fun s hs => by
    have h := mean_ineq (f := fun u => G n (w+u) - u * V n w) (f' := fun u => V n (w+u) - 1 * V n w) (B := C*n*|s|) (σ := s)
      (fun u _ => ((h2 n (w+u)).comp_const_add w u).sub ((hasDerivAt_id u).mul_const _)) (fun u hu => by
        rw [one_mul]
        exact (a u (hu.trans hs)).trans (mul_le_mul_of_nonneg_left hu hn))
    simp only [add_zero, zero_mul, sub_zero] at h
    rw [show G n (w+s) - G n w - s * V n w = G n (w+s) - s * V n w - G n w by ring]
    exact h.trans (le_of_eq (by ring))
  refine ⟨a σ hσ, b σ hσ, ?_⟩
  have h := mean_ineq (f := fun u => F n (w+u) - u * G n w - u^2/2 * V n w)
    (f' := fun u => G n (w+u) - 1 * G n w - ((2:ℕ):ℝ) * u^(2-1) / 2 * V n w) (B := C*n*|σ|^2) (σ := σ)
    (fun u _ => (((h1 n (w+u)).comp_const_add w u).sub ((hasDerivAt_id u).mul_const _)).sub
      (((hasDerivAt_pow 2 u).div_const 2).mul_const _)) (fun u hu => by
      rw [show G n (w+u) - 1 * G n w - ((2:ℕ):ℝ) * u^(2-1) / 2 * V n w = G n (w+u) - G n w - u * V n w by push_cast; ring]
      exact (b u (hu.trans hσ)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg u) hu 2) hn))
  simp only [add_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at h
  rw [show F n (w+σ) - F n w - σ * G n w - σ^2/2 * V n w = F n (w+σ) - σ * G n w - σ^2/2 * V n w - F n w by ring]
  exact h.trans (le_of_eq (by ring))

include hF

/-- The symmetric difference quotients of p of the first and of the second order. -/
theorem quotients {w σ : ℝ} (hw : |w - z₀| ≤ 1/2) (hσ0 : 0 < σ) (hσ : σ ≤ 1/2) {n : ℕ} (hn : 0 < n) :
    |(p (w+σ) - p (w-σ))/(2*σ) - G n w / n| ≤ C*σ^2 + C/(n*σ) ∧
    |(p (w+σ) + p (w-σ) - 2 * p w)/σ^2 - V n w / n| ≤ 2*C*σ + 4*C/(n*σ^2) := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.2 hn
  have hs : |σ| = σ := abs_of_pos hσ0
  obtain ⟨-, -, a1⟩ := taylor_bounds h1 h2 h3 hC hT hw (hs.le.trans hσ) n
  obtain ⟨-, -, a2⟩ := taylor_bounds h1 h2 h3 hC hT (σ := -σ) hw (by rw [abs_neg]; exact hs.le.trans hσ) n
  have hB : ∀ s, |s| ≤ 1/2 → |w + s - z₀| ≤ 1 := fun s hs => by
    have h := abs_add_le (w - z₀) s
    rw [show w + s - z₀ = w - z₀ + s by ring]
    linarith
  have b1 := hF n hn (w+σ) (hB σ (hs.le.trans hσ))
  have b2 := hF n hn (w+-σ) (hB (-σ) (by rw [abs_neg]; exact hs.le.trans hσ))
  have b3 := hF n hn w (hw.trans (by norm_num))
  rw [abs_neg] at a2
  rw [hs] at a1 a2
  rw [← sub_eq_add_neg] at a2 b2
  rw [abs_le] at a1 a2 b1 b2 b3
  constructor
  · rw [show (p (w+σ) - p (w-σ))/(2*σ) - G n w / n = ((p (w+σ) * n - p (w-σ) * n) - 2*σ*G n w)/(2*σ*n) by field_simp,
      abs_div, abs_of_pos (show 0 < 2*σ*(n:ℝ) by positivity), div_le_iff₀ (by positivity)]
    have e : (C*σ^2 + C/(n*σ)) * (2*σ*n) = 2*(C*n*σ^3) + 2*C := by field_simp
    rw [e, abs_le]
    constructor <;> linarith
  · rw [show (p (w+σ) + p (w-σ) - 2 * p w)/σ^2 - V n w / n =
        ((p (w+σ) * n + p (w-σ) * n - 2 * (p w * n)) - σ^2*V n w)/(σ^2*n) by field_simp,
      abs_div, abs_of_pos (show 0 < σ^2*(n:ℝ) by positivity), div_le_iff₀ (by positivity)]
    have e : (2*C*σ + 4*C/(n*σ^2)) * (σ^2*n) = 2*(C*n*σ^3) + 4*C := by field_simp
    rw [e, abs_le]
    constructor <;> linarith

/-- F_n''/n converges. -/
theorem second_exists {w : ℝ} (hw : |w - z₀| ≤ 1/2) : ∃ χ, Tendsto (fun n : ℕ => V n w / n) atTop (𝓝 χ) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨σ, hσ0, hσ, hσε⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1/2 ∧ 4*C*σ < ε/2 := by
    refine ⟨min (1/2) (ε/(8*C+1)/2), by positivity, min_le_left _ _, ?_⟩
    have h : 4*C*min (1/2) (ε/(8*C+1)/2) ≤ 4*C*(ε/(8*C+1)/2) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    refine h.trans_lt ?_
    rw [show 4*C*(ε/(8*C+1)/2) = ε * (2*C) / (8*C+1) by ring, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨M, hM⟩ := exists_nat_gt (16*C/(ε*σ^2))
  refine ⟨M+1, fun n hn => ?_⟩
  have hM' : (0:ℝ) < (M+1 : ℕ) := by positivity
  have hn' : ((M+1 : ℕ):ℝ) ≤ n := Nat.cast_le.2 hn
  have a1 := (quotients h1 h2 h3 hC hT hF hw hσ0 hσ (show 0 < n by omega)).2
  have a2 := (quotients h1 h2 h3 hC hT hF hw hσ0 hσ (show 0 < M+1 by omega)).2
  have a3 : 4*C/(n*σ^2) ≤ 4*C/((M+1 : ℕ)*σ^2) := by gcongr
  have a4 : 4*C/((M+1 : ℕ)*σ^2) < ε/4 := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hM
    have h : (M:ℝ) * (ε*σ^2) ≤ (M+1 : ℕ) * (ε*σ^2) := by push_cast; gcongr; linarith
    linarith
  rw [Real.dist_eq, show V n w / n - V (M+1) w / (M+1 : ℕ) = ((p (w+σ) + p (w-σ) - 2 * p w)/σ^2 - V (M+1) w / (M+1 : ℕ)) -
    ((p (w+σ) + p (w-σ) - 2 * p w)/σ^2 - V n w / n) by ring]
  refine (abs_sub _ _).trans_lt ?_
  linarith

include hp

theorem first_limit {w σ : ℝ} (hw : |w - z₀| ≤ 1/2) (hσ0 : 0 < σ) (hσ : σ ≤ 1/2) {n : ℕ} (hn : 0 < n) :
    |deriv p w - G n w / n| ≤ 2*C*σ^2 + C/(n*σ) := by
  let Q : ℝ → ℝ := fun s => (p (w+s) - p (w-s))/(2*s)
  have q1 : ∀ s, 0 < s → s ≤ 1/2 → |Q σ - Q s| ≤ C*σ^2 + C*s^2 := fun s hs0 hs => by
    have h : Tendsto (fun m : ℕ => C*σ^2 + C/(m*σ) + (C*s^2 + C/(m*s))) atTop (𝓝 (C*σ^2 + 0 + (C*s^2 + 0))) := by
      have h4 : ∀ r : ℝ, 0 < r → Tendsto (fun m : ℕ => C/(m*r)) atTop (𝓝 0) := fun r hr =>
        (tendsto_natCast_atTop_atTop.atTop_mul_const hr).const_div_atTop C
      exact (tendsto_const_nhds.add (h4 σ hσ0)).add (tendsto_const_nhds.add (h4 s hs0))
    rw [add_zero, add_zero] at h
    refine ge_of_tendsto h ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have a1 := (quotients h1 h2 h3 hC hT hF hw hσ0 hσ hm).1
    have a2 := (quotients h1 h2 h3 hC hT hF hw hs0 hs hm).1
    rw [show Q σ - Q s = (Q σ - G m w / m) - (Q s - G m w / m) by ring]
    exact (abs_sub _ _).trans (add_le_add a1 a2)
  have q2 : Tendsto Q (𝓝[>] 0) (𝓝 (deriv p w)) := by
    have h4 := (hp w).hasDerivAt.tendsto_slope_zero_right
    have h5 : HasDerivAt (fun s => p (w + (0 - s))) (deriv p w * (0 - 1)) 0 := by
      have h6 : HasDerivAt (fun s : ℝ => w + (0 - s)) (0 - 1) 0 :=
        ((hasDerivAt_const (0:ℝ) (0:ℝ)).sub (hasDerivAt_id 0)).const_add w
      refine HasDerivAt.comp (0:ℝ) (h₂ := p) ?_ h6
      rw [sub_zero, add_zero]
      exact (hp w).hasDerivAt
    have h6 := h5.tendsto_slope_zero_right
    have h7 := (h4.sub h6).div_const 2
    rw [show (deriv p w - deriv p w * (0-1))/2 = deriv p w by ring] at h7
    refine h7.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := (Set.mem_Ioi.1 hs).ne'
    simp only [Q, smul_eq_mul, zero_add, zero_sub, sub_zero, add_zero, ← sub_eq_add_neg]
    field_simp
    ring
  have q3 : |Q σ - deriv p w| ≤ C*σ^2 := by
    have h4 : Tendsto (fun s : ℝ => C*σ^2 + C*s^2) (𝓝[>] 0) (𝓝 (C*σ^2 + C*0^2)) :=
      ((tendsto_const_nhds.add (((continuous_id.pow 2).tendsto 0).const_mul C)).mono_left nhdsWithin_le_nhds)
    rw [zero_pow two_ne_zero, mul_zero, add_zero] at h4
    refine le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub q2).abs) h4 ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with s hs hs1
    exact q1 s hs hs1
  have q4 := (quotients h1 h2 h3 hC hT hF hw hσ0 hσ hn).1
  rw [show deriv p w - G n w / n = (Q σ - G n w / n) - (Q σ - deriv p w) by ring]
  refine (abs_sub _ _).trans ((add_le_add q4 q3).trans (le_of_eq ?_))
  ring

/-- √n|F_n'/n - p'| ≤ 3Cn^{-1/8}. -/
theorem first_rate {w : ℝ} (hw : |w - z₀| ≤ 1/2) {n : ℕ} (hn : 256 ≤ n) :
    Real.sqrt n * |deriv p w - G n w / n| ≤ 3*C / Real.sqrt (Real.sqrt (Real.sqrt n)) := by
  obtain ⟨a, ha⟩ : ∃ a, Real.sqrt (Real.sqrt (Real.sqrt n)) = a := ⟨_, rfl⟩
  have hn' : (256:ℝ) ≤ n := by exact_mod_cast hn
  have a1 : Real.sqrt (Real.sqrt n) = a^2 := by rw [← ha, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have a2 : Real.sqrt n = a^4 := by
    have h : Real.sqrt (Real.sqrt n)^2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
    rw [← h, a1]; ring
  have a3 : (n:ℝ) = a^8 := by
    have h : Real.sqrt n^2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    rw [← h, a2]; ring
  have a4 : 2 ≤ a := by
    rw [← ha]
    refine Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le ?_))
    norm_num
    exact hn
  have a5 : 0 < a := by linarith
  have h := first_limit h1 h2 h3 hC hT hF hp hw (σ := (a^3)⁻¹) (by positivity) (by
    rw [show (1/2:ℝ) = 2⁻¹ by norm_num]
    refine inv_anti₀ two_pos ?_
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) a4 3]) (n := n) (by omega)
  rw [ha, a2]
  rw [a3] at h ⊢
  calc a^4 * |deriv p w - G n w / a^8| ≤ a^4 * (2*C*(a^3)⁻¹^2 + C/(a^8*(a^3)⁻¹)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 2*C/a^2 + C/a := by field_simp
    _ ≤ 2*C/a + C/a := by
      have : 2*C/a^2 ≤ 2*C/a := div_le_div_of_nonneg_left (by positivity) a5 (by nlinarith)
      linarith
    _ = _ := by ring

/-- F_n'/n → p'. -/
theorem first_tendsto {w : ℝ} (hw : |w - z₀| ≤ 1/2) : Tendsto (fun n : ℕ => G n w / n) atTop (𝓝 (deriv p w)) := by
  have h : Tendsto (fun n : ℕ => 3*C / Real.sqrt (Real.sqrt (Real.sqrt n))) atTop (𝓝 0) := root_tendsto.const_div_atTop _
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h)
  filter_upwards [eventually_ge_atTop 256] with n hn
  refine le_trans ?_ (first_rate h1 h2 h3 hC hT hF hp hw hn)
  rw [Real.dist_eq, abs_sub_comm]
  have h1' : (1:ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ n))
  exact le_mul_of_one_le_left (abs_nonneg _) h1'

/-- **p is twice differentiable and F_n''/n → p''.** -/
theorem second_deriv {w : ℝ} (hw : |w - z₀| < 1/2) :
    Tendsto (fun n : ℕ => V n w / n) atTop (𝓝 (deriv (deriv p) w)) ∧ HasDerivAt (deriv p) (deriv (deriv p) w) w := by
  obtain ⟨χ, hχ⟩ := second_exists h1 h2 h3 hC hT hF hw.le
  have key : ∀ᶠ σ in 𝓝 (0:ℝ), |deriv p (w+σ) - deriv p w - σ • χ| ≤ C * |σ^2| := by
    have h : ∀ᶠ σ in 𝓝 (0:ℝ), |σ| < 1/2 - |w - z₀| := by
      have := (continuous_abs.tendsto (0:ℝ)).eventually (gt_mem_nhds (show |(0:ℝ)| < 1/2 - |w - z₀| by rw [abs_zero]; linarith))
      exact this
    filter_upwards [h] with σ hσ
    have hσ1 : |σ| ≤ 1/2 := hσ.le.trans (by linarith [abs_nonneg (w - z₀)])
    have hw1 : |w + σ - z₀| ≤ 1/2 := by
      have h4 := abs_add_le (w - z₀) σ
      rw [show w + σ - z₀ = w - z₀ + σ by ring]
      linarith
    have l1 := first_tendsto h1 h2 h3 hC hT hF hp hw1
    have l2 := first_tendsto h1 h2 h3 hC hT hF hp hw.le
    refine le_of_tendsto ((l1.sub l2).sub (hχ.const_smul σ)).abs ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := Nat.cast_pos.2 hn
    obtain ⟨-, a2, -⟩ := taylor_bounds h1 h2 h3 hC hT hw.le hσ1 n
    rw [smul_eq_mul, show G n (w+σ) / n - G n w / n - σ * (V n w / n) = (G n (w+σ) - G n w - σ * V n w)/n by ring, abs_div,
      abs_of_pos hn', div_le_iff₀ hn', abs_pow]
    exact a2.trans (le_of_eq (by ring))
  have hd : HasDerivAt (deriv p) χ w := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    exact (Asymptotics.IsBigO.of_bound C key).trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two)
  rw [hd.deriv]
  exact ⟨hχ, hd⟩

/-- F_n''(z_n)/n → p''(z₀) for z_n → z₀. -/
theorem second_seq {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun n : ℕ => V n (z n) / n) atTop (𝓝 (deriv (deriv p) z₀)) := by
  have h4 := (second_deriv h1 h2 h3 hC hT hF hp (w := z₀) (by simp)).1
  have h5 : Tendsto (fun n => C * |z n - z₀|) atTop (𝓝 0) := by
    have := ((hz.sub_const z₀).abs).const_mul C
    rwa [sub_self, abs_zero, mul_zero] at this
  have h6 : Tendsto (fun n : ℕ => V n (z n) / n - V n z₀ / n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h5
    have h7 := (hz.sub_const z₀).abs.eventually (Iic_mem_nhds (show |z₀ - z₀| < 1/2 by simp))
    filter_upwards [h7, eventually_gt_atTop 0] with n h8 hn
    have hn' : (0:ℝ) < n := Nat.cast_pos.2 hn
    obtain ⟨a1, -, -⟩ := taylor_bounds h1 h2 h3 hC hT (w := z₀) (σ := z n - z₀) (by simp) h8 n
    rw [add_sub_cancel] at a1
    rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hn', div_le_iff₀ hn']
    exact a1.trans (le_of_eq (by ring))
  have := h6.add h4
  simpa using this

theorem second_cont : ContinuousAt (deriv (deriv p)) z₀ := by
  have h4 := (second_deriv h1 h2 h3 hC hT hF hp (w := z₀) (by simp)).1
  have h5 : Tendsto (fun w => C * |w - z₀|) (𝓝 z₀) (𝓝 0) := by
    have h : Continuous fun w : ℝ => C * |w - z₀| := by fun_prop
    simpa using h.tendsto z₀
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h5)
  filter_upwards [Metric.ball_mem_nhds z₀ (show (0:ℝ) < 1/2 by norm_num)] with w hw
  rw [Metric.mem_ball, Real.dist_eq] at hw
  have h6 := (second_deriv h1 h2 h3 hC hT hF hp hw).1
  rw [Real.dist_eq]
  refine le_of_tendsto (h6.sub h4).abs ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨a1, -, -⟩ := taylor_bounds h1 h2 h3 hC hT (w := z₀) (σ := w - z₀) (by simp) hw.le n
  rw [add_sub_cancel] at a1
  rw [← sub_div, abs_div, abs_of_pos hn', div_le_iff₀ hn']
  exact a1.trans (le_of_eq (by ring))

/-- **F_n(z_n+t/√n) - F_n(z_n) - t√n p'(z_n) → p''(z₀)t²/2** for z_n → z₀. -/
theorem exponent_limit {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 z₀)) (t : ℝ) :
    Tendsto (fun n : ℕ => F n (z n + t / Real.sqrt n) - F n (z n) - t * Real.sqrt n * deriv p (z n)) atTop
      (𝓝 (deriv (deriv p) z₀ * t^2 / 2)) := by
  have hsq : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have b1 := (second_seq h1 h2 h3 hC hT hF hp hz).mul_const (t^2/2)
  have b2 : Tendsto (fun n : ℕ => C*|t|^3 / Real.sqrt n + |t| * (3*C / Real.sqrt (Real.sqrt (Real.sqrt n)))) atTop (𝓝 0) := by
    have := (hsq.const_div_atTop (C*|t|^3)).add ((root_tendsto.const_div_atTop (3*C)).const_mul |t|)
    simpa using this
  have b3 : Tendsto (fun n : ℕ => F n (z n + t / Real.sqrt n) - F n (z n) - t * Real.sqrt n * deriv p (z n) -
      V n (z n) / n * (t^2/2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ b2
    have h7 := (hz.sub_const z₀).abs.eventually (Iic_mem_nhds (show |z₀ - z₀| < 1/2 by simp))
    have h8 := (hsq.const_div_atTop |t|).eventually (Iic_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
    filter_upwards [h7, h8, eventually_ge_atTop 256] with n h9 h10 hn
    have hn' : (0:ℝ) < n := Nat.cast_pos.2 (by omega)
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
    have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn'.le
    have e : |t / Real.sqrt n| = |t| / Real.sqrt n := by rw [abs_div, abs_of_pos hs]
    obtain ⟨-, -, a3⟩ := taylor_bounds h1 h2 h3 hC hT (w := z n) (σ := t / Real.sqrt n) h9 (by rw [e]; exact h10) n
    have a4 := first_rate h1 h2 h3 hC hT hF hp (w := z n) h9 hn
    have e1 : F n (z n + t / Real.sqrt n) - F n (z n) - t * Real.sqrt n * deriv p (z n) - V n (z n) / n * (t^2/2) =
        (F n (z n + t / Real.sqrt n) - F n (z n) - t / Real.sqrt n * G n (z n) - (t / Real.sqrt n)^2/2 * V n (z n)) -
        t * (Real.sqrt n * (deriv p (z n) - G n (z n) / n)) := by
      have aux : ∀ r m g : ℝ, 0 < r → r*r = m → t / r * g = t * (r * (g / m)) := fun r m g hr h => by
        rw [← h]; field_simp
      have e2 := aux _ _ (G n (z n)) hs hss
      have e3 : (t / Real.sqrt n)^2 = t^2/n := by rw [div_pow, Real.sq_sqrt hn'.le]
      rw [e2, e3]; ring
    rw [Real.norm_eq_abs, e1]
    refine (abs_sub _ _).trans (add_le_add (a3.trans (le_of_eq ?_)) ?_)
    · rw [e, div_pow, show Real.sqrt n^3 = n * Real.sqrt n by rw [pow_succ, pow_two, hss]]
      field_simp
    · rw [abs_mul, abs_mul, abs_of_pos hs]
      exact mul_le_mul_of_nonneg_left a4 (abs_nonneg t)
  have := b3.add b1
  rw [zero_add] at this
  refine (this.congr fun n => by ring).trans (le_of_eq ?_)
  congr 1; ring
end Taylor
end Calculus

#print axioms second_deriv
#print axioms second_cont
#print axioms exponent_limit

end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
