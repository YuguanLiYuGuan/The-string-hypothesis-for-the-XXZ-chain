import AnnalsGibbs.ClaudeTBASite
import AnnalsGibbs.ClaudeTBAEqDens

/-!
The bare energy (7.1) and its sum over an ideal string (14_limits.tex, "Energy from the rapidities").
With 𝗌(v) = ϕ(2v), 𝖼 = 𝗌' and [1] = 𝗌(η) = ig one has 𝖼(v)/𝗌(v) = 2 ϕ'(2v)/ϕ(2v).  The interior terms of a
string telescope and leave 4πg a_j, or 4π sin(t) σ_j K_{A_j} in the easy plane.
-/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Raw

/-- (7.1): [1](𝖼((w+η)/2)/𝗌((w+η)/2) - 𝖼((w-η)/2)/𝗌((w-η)/2)), η = it, [1] = ig. -/
def bare (ϕ : ℂ → ℂ) (g t : ℝ) (w : ℂ) : ℂ :=
  (g * Complex.I) * (2 * logDeriv ϕ (w + t * Complex.I) - 2 * logDeriv ϕ (w - t * Complex.I))

/-! ### Closed forms -/

theorem dlog_R (v : ℂ) : logDeriv phiR v = 1 / v := by
  have h3 : HasDerivAt phiR (1/2) v := by unfold phiR; exact (hasDerivAt_id v).div_const 2
  rw [logDeriv_apply, h3.deriv]
  unfold phiR
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · field_simp

theorem dlog_T (v : ℂ) : logDeriv phiT v = Complex.cos (v/2) / (2 * Complex.sin (v/2)) := by
  have h3 : HasDerivAt phiT (Complex.cos (v/2) * (1/2)) v := by
    have h4 : HasDerivAt (fun v : ℂ => v/2) (1/2) v := (hasDerivAt_id v).div_const 2
    exact h4.csin
  rw [logDeriv_apply, h3.deriv]
  unfold phiT
  rw [mul_comm 2, ← div_div]
  ring

theorem dlog_H (v : ℂ) : logDeriv phiH v = Complex.cosh (v/2) / (2 * Complex.sinh (v/2)) := by
  have h3 : HasDerivAt phiH (Complex.cosh (v/2) * (1/2)) v := by
    have h4 : HasDerivAt (fun v : ℂ => v/2) (1/2) v := (hasDerivAt_id v).div_const 2
    exact h4.csinh
  rw [logDeriv_apply, h3.deriv]
  unfold phiH
  rw [mul_comm 2, ← div_div]
  ring

/-- cosh t - cos w = 2 sin((w+η)/2) sin((w-η)/2). -/
theorem den_T (t : ℝ) (w : ℂ) : (Real.cosh t - Complex.cos w) =
    2 * (Complex.sin ((w + t * Complex.I)/2) * Complex.sin ((w - t * Complex.I)/2)) := by
  have h3 := Complex.cos_sub_cos (t * Complex.I) w
  rw [Complex.cos_mul_I, ← Complex.ofReal_cosh] at h3
  rw [h3]
  have e : (t * Complex.I - w) / 2 = -((w - t * Complex.I)/2) := by ring
  rw [e, Complex.sin_neg, add_comm (t * Complex.I) w]
  ring

/-- cosh w - cos t = 2 sinh((w+η)/2) sinh((w-η)/2). -/
theorem den_H (t : ℝ) (w : ℂ) : (Complex.cosh w - Real.cos t) =
    2 * (Complex.sinh ((w + t * Complex.I)/2) * Complex.sinh ((w - t * Complex.I)/2)) := by
  have h3 := Complex.cosh_add ((w + t * Complex.I)/2) ((w - t * Complex.I)/2)
  have h4 := Complex.cosh_sub ((w + t * Complex.I)/2) ((w - t * Complex.I)/2)
  have a1 : (w + t * Complex.I)/2 + (w - t * Complex.I)/2 = w := by ring
  have a2 : (w + t * Complex.I)/2 - (w - t * Complex.I)/2 = t * Complex.I := by ring
  rw [a1] at h3
  rw [a2, Complex.cosh_mul_I, ← Complex.ofReal_cos] at h4
  rw [h3, h4]; ring

/-- Δ = 1: the bare energy is 4/(1+w²). -/
theorem bare_line {w : ℂ} (h1 : w + Complex.I ≠ 0) (h2 : w - Complex.I ≠ 0) :
    bare phiR 1 1 w = 4 / (1 + w^2) := by
  have h4 : (1 + w^2) = (w + Complex.I) * (w - Complex.I) := by linear_combination Complex.I_sq
  unfold bare
  rw [Complex.ofReal_one, one_mul, dlog_R, dlog_R, h4]
  field_simp
  linear_combination (-4) * Complex.I_sq

theorem bare_alg {S a a' b b' : ℂ} (h1 : a ≠ 0) (h2 : b ≠ 0) (e : b * a' - b' * a = -(S * Complex.I)) :
    S * Complex.I * (2 * (a' / (2 * a)) - 2 * (b' / (2 * b))) = 2 * S^2 / (2 * (a * b)) := by
  field_simp
  linear_combination S * Complex.I * e - S^2 * Complex.I_sq

/-- Δ > 1: the bare energy is 2 sinh² t/(cosh t - cos w). -/
theorem bare_circle (t : ℝ) {w : ℂ} (h1 : phiT (w + t * Complex.I) ≠ 0) (h2 : phiT (w - t * Complex.I) ≠ 0) :
    bare phiT (Real.sinh t) t w = 2 * Real.sinh t ^ 2 / (Real.cosh t - Complex.cos w) := by
  unfold phiT at h1 h2
  have e2 : Complex.sin ((w - t * Complex.I)/2 - (w + t * Complex.I)/2) = -(Real.sinh t * Complex.I) := by
    have e : (w - t * Complex.I)/2 - (w + t * Complex.I)/2 = -(t * Complex.I) := by ring
    rw [e, Complex.sin_neg, Complex.sin_mul_I, Complex.ofReal_sinh]
  rw [Complex.sin_sub] at e2
  unfold bare
  rw [dlog_T, dlog_T, den_T]
  exact bare_alg h1 h2 e2

/-- Δ < 1: the bare energy is 2 sin² t/(cosh w - cos t). -/
theorem bare_plane (t : ℝ) {w : ℂ} (h1 : phiH (w + t * Complex.I) ≠ 0) (h2 : phiH (w - t * Complex.I) ≠ 0) :
    bare phiH (Real.sin t) t w = 2 * Real.sin t ^ 2 / (Complex.cosh w - Real.cos t) := by
  unfold phiH at h1 h2
  have e2 : Complex.sinh ((w - t * Complex.I)/2 - (w + t * Complex.I)/2) = -(Real.sin t * Complex.I) := by
    have e : (w - t * Complex.I)/2 - (w + t * Complex.I)/2 = -(t * Complex.I) := by ring
    rw [e, Complex.sinh_neg, Complex.sinh_mul_I, Complex.ofReal_sin]
  rw [Complex.sinh_sub] at e2
  unfold bare
  rw [dlog_H, dlog_H, den_H]
  exact bare_alg h1 h2 e2

/-- The bare energy has period 2π for Δ > 1. -/
theorem bare_perT (g t : ℝ) (w : ℂ) : bare phiT g t (w + 2 * π) = bare phiT g t w := by
  have h : ∀ v : ℂ, logDeriv phiT (v + 2 * π) = logDeriv phiT v := fun v => by
    rw [dlog_T, dlog_T, show (v + 2 * π)/2 = v/2 + π by ring, Complex.cos_add_pi, Complex.sin_add_pi, mul_neg, neg_div_neg_eq]
  unfold bare
  rw [show w + 2 * π + t * Complex.I = w + t * Complex.I + 2 * π by ring,
    show w + 2 * π - t * Complex.I = w - t * Complex.I + 2 * π by ring, h, h]

/-- The bare energy has period 2πi for Δ < 1. -/
theorem bare_perH (g t : ℝ) (w : ℂ) : bare phiH g t (w + 2 * π * Complex.I) = bare phiH g t w := by
  have h : ∀ v : ℂ, logDeriv phiH (v + 2 * π * Complex.I) = logDeriv phiH v := fun v => by
    have e1 : Complex.cosh (v/2 + π * Complex.I) = - Complex.cosh (v/2) := by
      rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_pi, Complex.sin_pi]; ring
    have e2 : Complex.sinh (v/2 + π * Complex.I) = - Complex.sinh (v/2) := by
      rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_pi, Complex.sin_pi]; ring
    rw [dlog_H, dlog_H, show (v + 2 * π * Complex.I)/2 = v/2 + π * Complex.I by ring, e1, e2, mul_neg, neg_div_neg_eq]
  unfold bare
  rw [show w + 2 * π * Complex.I + t * Complex.I = w + t * Complex.I + 2 * π * Complex.I by ring,
    show w + 2 * π * Complex.I - t * Complex.I = w - t * Complex.I + 2 * π * Complex.I by ring, h, h]

/-! ### Strings -/

/-- **The interior terms of a string telescope.**  Over the n members x + iφ + (2r-n-1)η of a string the bare
energies add up to 4πg a(n, φ; x). -/
theorem bare_string {ϕ : ℂ → ℂ} (hd : Differentiable ℂ ϕ) (g t : ℝ) (n : ℕ) {φ x : ℝ}
    (hx : ∀ l : ℤ, ϕ (x + φ * Complex.I + l * (t * Complex.I)) ≠ 0) :
    ∑ r ∈ range n, bare ϕ g t (x + φ * Complex.I + ((2*(r+1) - n - 1 : ℤ) : ℂ) * (t * Complex.I)) =
      4 * π * g * rawA ϕ t n φ x := by
  -- the telescoping sum
  set L : ℤ → ℂ := fun l => logDeriv ϕ (x + φ * Complex.I + l * (t * Complex.I)) with hL
  have h1 : ∀ r : ℕ, bare ϕ g t (x + φ * Complex.I + ((2*(r+1) - n - 1 : ℤ) : ℂ) * (t * Complex.I)) =
      2 * (g * Complex.I) * (L (2*((r+1:ℕ):ℤ) - n) - L (2*(r:ℤ) - n)) := by
    intro r
    unfold bare
    have e1 : (x + φ * Complex.I + ((2*(r+1) - n - 1 : ℤ) : ℂ) * (t * Complex.I) + t * Complex.I : ℂ) =
        x + φ * Complex.I + ((2*((r+1:ℕ):ℤ) - n : ℤ) : ℂ) * (t * Complex.I) := by push_cast; ring
    have e2 : (x + φ * Complex.I + ((2*(r+1) - n - 1 : ℤ) : ℂ) * (t * Complex.I) - t * Complex.I : ℂ) =
        x + φ * Complex.I + ((2*(r:ℤ) - n : ℤ) : ℂ) * (t * Complex.I) := by push_cast; ring
    rw [e1, e2]
    ring
  rw [Finset.sum_congr rfl fun r _ => h1 r, ← Finset.mul_sum,
    Finset.sum_range_sub (fun r : ℕ => L (2*(r:ℤ) - n)) n]
  -- the kernel (7.2)
  have h2 : ∀ l : ℤ, HasDerivAt (fun z : ℂ => ϕ (z + φ * Complex.I + l * (t * Complex.I)))
      (deriv ϕ (x + φ * Complex.I + l * (t * Complex.I))) x := by
    intro l
    have h3 : HasDerivAt (fun z : ℂ => z + φ * Complex.I + l * (t * Complex.I)) 1 x :=
      ((hasDerivAt_id (x:ℂ)).add_const _).add_const _
    have h4 := (hd (x + φ * Complex.I + l * (t * Complex.I))).hasDerivAt.comp (x:ℂ) h3
    rw [mul_one] at h4
    exact h4
  have h5 : rawA ϕ t n φ x = -(1 / (2 * π * Complex.I)) * (L n - L (-n)) := by
    unfold rawA
    congr 1
    have e3 : (fun z : ℂ => ϕ (z + φ * Complex.I + ((n:ℕ):ℤ) * (t * Complex.I)) / ϕ (z + φ * Complex.I - ((n:ℕ):ℤ) * (t * Complex.I))) =
        fun z : ℂ => ϕ (z + φ * Complex.I + ((n:ℕ):ℤ) * (t * Complex.I)) / ϕ (z + φ * Complex.I + ((-n:ℤ):ℂ) * (t * Complex.I)) := by
      funext z; congr 2; push_cast; ring
    rw [e3]
    refine (logDeriv_div (f := fun z : ℂ => ϕ (z + φ * Complex.I + ((n:ℕ):ℤ) * (t * Complex.I)))
      (g := fun z : ℂ => ϕ (z + φ * Complex.I + ((-n:ℤ):ℂ) * (t * Complex.I))) (x:ℂ) (hx _) (hx _)
      (h2 _).differentiableAt (h2 _).differentiableAt).trans ?_
    rw [logDeriv_apply, logDeriv_apply, (h2 _).deriv, (h2 _).deriv]
    rfl
  have e4 : (2*(n:ℤ) - n) = n := by ring
  have e5 : (2*((0:ℕ):ℤ) - n) = -n := by push_cast; ring
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [h5, e4, e5]
  field_simp
  linear_combination (4 * (L n - L (-n)) * g) * Complex.I_sq

/-- Δ = 1: 4π a_n. -/
theorem bare_string_line (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    ∑ r ∈ range n, bare phiR 1 1 (x + ((2*(r+1) - n - 1 : ℤ) : ℂ) * Complex.I) = ((4 * π * aLine n x : ℝ) : ℂ) := by
  have h := bare_string (ϕ := phiR) (by unfold phiR; fun_prop) 1 1 n (phiR_ne hx 0)
  simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_one, one_mul, mul_one] at h
  have h2 := rawA_line n x
  rw [h, show rawA phiR 1 (n:ℤ) 0 x = (aLine n x : ℂ) from h2]
  push_cast; ring

/-- Δ > 1: 4πg a_n, g = sinh t. -/
theorem bare_string_circle {t : ℝ} (ht : 0 < t) (n : ℕ) {x : ℝ} (hx : (x : Circ) ≠ 0) :
    ∑ r ∈ range n, bare phiT (Real.sinh t) t (x + ((2*(r+1) - n - 1 : ℤ) : ℂ) * (t * Complex.I)) =
      ((4 * π * Real.sinh t * aCirc (n * t) (x : Circ) : ℝ) : ℂ) := by
  have h := bare_string (ϕ := phiT) (by unfold phiT; fun_prop) (Real.sinh t) t n (phiT_ne hx 0)
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
  rw [h, rawA_circle ht n x]
  push_cast; ring

open Plane in
/-- Δ < 1: 4π sin(πα) σ_i K_{A_i}. -/
theorem bare_string_plane (α : ℝ) (i : Species) {x : ℝ} (hx : x ≠ 0) :
    ∑ r ∈ range (i.len α), bare phiH (Real.sin (π*α)) (π*α)
      (x + i.phase α * Complex.I + ((2*(r+1) - i.len α - 1 : ℤ) : ℂ) * ((π*α : ℝ) * Complex.I)) =
      ((4 * π * Real.sin (π*α) * (i.sg α * KK (i.wid α) x) : ℝ) : ℂ) := by
  have h := bare_string (ϕ := phiH) (by unfold phiH; fun_prop) (Real.sin (π*α)) (π*α) (i.len α) (phiH_ne hx (i.phase α))
  rw [h, rawA_plane α i x, Species.a_eq]
  push_cast; ring

#print axioms bare_line
#print axioms bare_circle
#print axioms bare_plane
#print axioms bare_string_line
#print axioms bare_string_circle
#print axioms bare_string_plane
end XXZ.AnnalsGibbs.TBA.Raw
