import AnnalsGibbs.ClaudeTBARaw
import AnnalsGibbs.ClaudeTBAFourier

/-!
Section 7: the factor of one site, and the formulas (7.8)-(7.10) for Δ ≥ 1.

Passing one site a string of n members leaves the two factors in (7.2).  For Δ ≥ 1 the transforms of
M_ij = δ_ij δ_0 + B_ij are G_i â_j for i ≤ j, with G_i = 2 cosh(tk) sinh(itk)/sinh(tk).
-/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA

/-! ### One site -/

namespace Raw

/-- The factors of the members of a string cancel up to the two outermost ones. -/
theorem site_cancel {M : Type*} [CommMonoid M] (f : ℤ → M) (n : ℕ) :
    (∏ r ∈ range n, f (2*(r+1) - n)) * f (-n) = (∏ r ∈ range n, f (2*(r+1) - n - 2)) * f n := by
  have h1 : ∏ r ∈ range (n+1), f (2*(r:ℤ) - n) = (∏ r ∈ range n, f (2*(r+1) - n)) * f (-n) := by
    rw [Finset.prod_range_succ' (fun r : ℕ => f (2*(r:ℤ) - n)) n]
    have a1 : ∀ r : ℕ, f (2*((r+1:ℕ):ℤ) - n) = f (2*(r+1) - n) := fun r => by push_cast; rfl
    have a2 : f (2*((0:ℕ):ℤ) - n) = f (-n) := by congr 1; push_cast; ring
    simp only [a1, a2]
  have h2 : ∏ r ∈ range (n+1), f (2*(r:ℤ) - n) = (∏ r ∈ range n, f (2*(r+1) - n - 2)) * f n := by
    rw [Finset.prod_range_succ (fun r : ℕ => f (2*(r:ℤ) - n)) n]
    have a1 : ∀ r : ℕ, f (2*(r:ℤ) - n) = f (2*(r+1) - n - 2) := fun r => by congr 1; ring
    have a2 : f (2*(n:ℤ) - n) = f n := by congr 1; ring
    rw [a2, Finset.prod_congr rfl fun r _ => a1 r]
  rw [← h1, h2]

/-- -(2πi)⁻¹ times the logarithmic derivative of the product over the n members x + iφ + (2r-n-1)η
of a string of the factors ϕ(· + η)/ϕ(· - η) of one site. -/
def rawSite (ϕ : ℂ → ℂ) (t : ℝ) (n : ℕ) (φ x : ℝ) : ℂ := -(1 / (2 * π * Complex.I)) *
  logDeriv (fun z => ∏ r ∈ range n, (ϕ (z + φ * Complex.I + ((2*(r+1) - n : ℤ) : ℂ) * (t * Complex.I)) /
      ϕ (z + φ * Complex.I + ((2*(r+1) - n - 2 : ℤ) : ℂ) * (t * Complex.I)))) x

/-- Passing one site leaves just the two factors in (7.2). -/
theorem rawSite_eq {ϕ : ℂ → ℂ} (hc : Continuous ϕ) (t : ℝ) (n : ℕ) {φ x : ℝ}
    (hx : ∀ l : ℤ, ϕ (x + φ * Complex.I + l * (t * Complex.I)) ≠ 0) :
    rawSite ϕ t n φ x = rawA ϕ t n φ x := by
  unfold rawSite rawA
  congr 1
  have h1 : ∀ l : ℤ, ∀ᶠ z : ℂ in 𝓝 (x:ℂ), ϕ (z + φ * Complex.I + l * (t * Complex.I)) ≠ 0 := fun l =>
    (show Continuous fun z : ℂ => ϕ (z + φ * Complex.I + l * (t * Complex.I)) by fun_prop).continuousAt.eventually_ne
      (hx l)
  have h2 : ∀ᶠ z : ℂ in 𝓝 (x:ℂ), ∀ r ∈ range n,
      ϕ (z + φ * Complex.I + ((2*(r+1) - n - 2 : ℤ) : ℂ) * (t * Complex.I)) ≠ 0 :=
    (Filter.eventually_all_finset _).2 fun r _ => h1 _
  have h3 : (fun z : ℂ => ∏ r ∈ range n, (ϕ (z + φ * Complex.I + ((2*(r+1) - n : ℤ) : ℂ) * (t * Complex.I)) /
      ϕ (z + φ * Complex.I + ((2*(r+1) - n - 2 : ℤ) : ℂ) * (t * Complex.I)))) =ᶠ[𝓝 (x:ℂ)]
      fun z => ϕ (z + φ * Complex.I + ((n:ℕ):ℤ) * (t * Complex.I)) /
        ϕ (z + φ * Complex.I - ((n:ℕ):ℤ) * (t * Complex.I)) := by
    filter_upwards [h2, h1 (-n)] with z h4 h5
    have h6 := site_cancel (fun l : ℤ => ϕ (z + φ * Complex.I + (l:ℂ) * (t * Complex.I))) n
    have h7 : ϕ (z + φ * Complex.I + ((-n : ℤ) : ℂ) * (t * Complex.I)) =
        ϕ (z + φ * Complex.I - ((n:ℕ):ℤ) * (t * Complex.I)) := by congr 1; push_cast; ring
    have h8 := Finset.prod_ne_zero_iff.2 h4
    simp only [h7] at h6
    rw [h7] at h5
    rw [Finset.prod_div_distrib, div_eq_div_iff h8 h5, h6, mul_comm]
  unfold logDeriv
  simp only [Pi.div_apply]
  rw [h3.deriv_eq, h3.eq_of_nhds]

/-- For real x ≠ 0 no factor vanishes, Δ = 1. -/
theorem phiR_ne {x : ℝ} (hx : x ≠ 0) (φ : ℝ) (l : ℤ) :
    phiR (x + φ * Complex.I + l * (((1:ℝ):ℂ) * Complex.I)) ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  unfold phiR at h1
  apply hx
  have h2 : ((x:ℂ) + φ * Complex.I + l * (((1:ℝ):ℂ) * Complex.I)) / 2 =
      ((x/2 : ℝ) : ℂ) + (((φ + l)/2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h2] at h1
  simp at h1
  exact h1

/-- Δ = 1: the source a_n = n/(π(x² + n²)) is the kernel of one site. -/
theorem rawSite_line (n : ℕ) {x : ℝ} (hx : x ≠ 0) : rawSite phiR 1 n 0 x = (aLine n x : ℂ) := by
  rw [rawSite_eq (by unfold phiR; fun_prop) 1 n (phiR_ne hx 0)]
  exact rawA_line n x

theorem phiT_ne {t : ℝ} {x : ℝ} (hx : (x : Circ) ≠ 0) (φ : ℝ) (l : ℤ) :
    phiT (x + φ * Complex.I + l * ((t:ℂ) * Complex.I)) ≠ 0 := by
  intro h
  unfold phiT at h
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h
  apply hx
  have h1 := congrArg Complex.re hk
  have h2 : ((x:ℂ) + φ * Complex.I + l * ((t:ℂ) * Complex.I)) / 2 =
      ((x/2 : ℝ) : ℂ) + (((φ + l * t)/2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h3 : (k:ℂ) * π = ((k * π : ℝ) : ℂ) := by push_cast; ring
  rw [h2, h3] at h1
  simp at h1
  refine (AddCircle.coe_eq_zero_iff (2*π)).2 ⟨k, ?_⟩
  rw [zsmul_eq_mul]
  linarith

/-- Δ > 1. -/
theorem rawSite_circle {t : ℝ} (ht : 0 < t) (n : ℕ) {x : ℝ} (hx : (x : Circ) ≠ 0) :
    rawSite phiT t n 0 x = (aCirc (n * t) (x : Circ) : ℂ) := by
  rw [rawSite_eq (by unfold phiT; fun_prop) t n (phiT_ne hx 0)]
  exact rawA_circle ht n x

theorem phiH_ne {t : ℝ} {x : ℝ} (hx : x ≠ 0) (φ : ℝ) (l : ℤ) :
    phiH (x + φ * Complex.I + l * ((t:ℂ) * Complex.I)) ≠ 0 := by
  intro h
  unfold phiH at h
  have h3 : Complex.sin (((x:ℂ) + φ * Complex.I + l * ((t:ℂ) * Complex.I)) / 2 * Complex.I) = 0 := by
    rw [Complex.sin_mul_I, h, zero_mul]
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h3
  have h4 := congrArg Complex.im hk
  have h5 : ((x:ℂ) + φ * Complex.I + l * ((t:ℂ) * Complex.I)) / 2 * Complex.I =
      ((-((φ + l * t)/2) : ℝ) : ℂ) + ((x/2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination (((φ:ℂ) + l * t)/2) * Complex.I_sq
  have h6 : (k:ℂ) * π = ((k * π : ℝ) : ℂ) := by push_cast; ring
  rw [h5, h6] at h4
  simp at h4
  exact hx h4

open Plane in
/-- Δ < 1: the source a_i of a species is the kernel of one site. -/
theorem rawSite_plane (α : ℝ) (i : Species) {x : ℝ} (hx : x ≠ 0) :
    rawSite phiH (π * α) (i.len α) (i.phase α) x = (i.a α x : ℂ) := by
  rw [rawSite_eq (by unfold phiH; fun_prop) (π * α) (i.len α) (phiH_ne hx _)]
  exact rawA_plane α i x

end Raw

/-! ### (7.9) and (7.10) for Δ ≥ 1 -/

namespace Axis

/-- G_n = Σ_{l=0}^n w_{n,l} cosh((n-2l)tk). -/
def Gx (t : ℝ) (n : ℕ) (k : ℝ) : ℝ :=
  ∑ l ∈ range (n+1), (Scat.w n l : ℝ) * Real.cosh ((n - 2*l) * (t * k))

theorem continuous_Gx (t : ℝ) (n : ℕ) : Continuous (Gx t n) := by unfold Gx; fun_prop

theorem Gx_trap (t : ℝ) {n : ℕ} (hn : 1 ≤ n) (k : ℝ) :
    Gx t n k = ∑ l ∈ range n, (Real.cosh ((n - 2*l) * (t*k)) + Real.cosh ((n - 2*(l+1)) * (t*k))) := by
  unfold Gx
  rw [Scat.sum_w (fun l => Real.cosh ((n - 2*l) * (t * k))) hn]
  unfold Plane.trap
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast; ring_nf

/-- G_n sinh(tk) = 2 cosh(tk) sinh(ntk). -/
theorem Gx_sinh (t : ℝ) {n : ℕ} (hn : 1 ≤ n) (k : ℝ) :
    Gx t n k * Real.sinh (t*k) = 2 * Real.cosh (t*k) * Real.sinh (n * (t*k)) := by
  have h : ∀ m : ℕ, (∑ l ∈ range m, (Real.cosh ((n - 2*l) * (t*k)) + Real.cosh ((n - 2*(l+1)) * (t*k)))) *
      Real.sinh (t*k) = Real.cosh (t*k) * (Real.sinh (n * (t*k)) - Real.sinh ((n - 2*m) * (t*k))) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      set y := t * k
      have e1 : ((n:ℝ) - 2*m) * y = (n - 2*m - 1) * y + y := by ring
      have e2 : ((n:ℝ) - 2*(m+1)) * y = (n - 2*m - 1) * y - y := by ring
      push_cast
      rw [e1, e2, Real.cosh_add, Real.cosh_sub, Real.sinh_add, Real.sinh_sub]
      ring
  rw [Gx_trap t hn, h n]
  have e : ((n:ℝ) - 2*n) * (t*k) = -(n * (t*k)) := by ring
  rw [e, Real.sinh_neg]; ring

/-- G_n = 2 cosh(tk) sinh(ntk)/sinh(tk), and G_n = 2n at k = 0. -/
theorem Gx_closed (t : ℝ) (ht : t ≠ 0) {n : ℕ} (hn : 1 ≤ n) (k : ℝ) :
    Gx t n k = if k = 0 then 2 * (n:ℝ) else 2 * Real.cosh (t*k) * Real.sinh (n * (t*k)) / Real.sinh (t*k) := by
  split_ifs with hk
  · subst hk
    rw [Gx_trap t hn]
    simp only [mul_zero, Real.cosh_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  · have h1 : Real.sinh (t*k) ≠ 0 := fun h => by
      rw [Real.sinh_eq_zero] at h
      exact (mul_ne_zero ht hk) h
    rw [eq_div_iff h1, Gx_sinh t hn]

theorem Gx_one (t k : ℝ) : Gx t 1 k = 2 * Real.cosh (t*k) := by
  rw [Gx_trap t le_rfl, Finset.sum_range_one]
  push_cast
  rw [show ((1:ℝ) - 2*0) * (t*k) = t*k by ring, show ((1:ℝ) - 2*(0+1)) * (t*k) = -(t*k) by ring,
    Real.cosh_neg]
  ring

/-- (7.10): G_1 ŝ = 1. -/
theorem Gx_first (t k : ℝ) : Gx t 1 k * (1 / (2 * Real.cosh (t*k))) = 1 := by
  rw [Gx_one]
  have := (Real.cosh_pos (t*k)).ne'
  field_simp

/-- (7.10): r_i(â_i G_{i+1} - â_{i+1} G_i) = 1 with r_i = ŝ. -/
theorem Gx_wronskian {t : ℝ} (ht : 0 < t) {i : ℕ} (hi : 1 ≤ i) (k : ℝ) :
    1 / (2 * Real.cosh (t*k)) * (Real.exp (-(i * t * |k|)) * Gx t (i+1) k -
      Real.exp (-((i+1:ℕ) * t * |k|)) * Gx t i k) = 1 := by
  have hc := (Real.cosh_pos (t*k)).ne'
  by_cases hk : k = 0
  · subst hk
    rw [Gx_closed t ht.ne' hi, Gx_closed t ht.ne' (by omega), ite_eq_left rfl, ite_eq_left rfl]
    simp only [mul_zero, abs_zero, neg_zero, Real.exp_zero, Real.cosh_zero]
    push_cast; ring
  · have hs : Real.sinh (t*k) ≠ 0 := fun h => by
      rw [Real.sinh_eq_zero] at h
      exact (mul_ne_zero ht.ne' hk) h
    have h1 := Gx_sinh t (show 1 ≤ i+1 by omega) k
    have h2 := Gx_sinh t hi k
    have key : (Real.exp (-(i * t * |k|)) * Gx t (i+1) k -
        Real.exp (-((i+1:ℕ) * t * |k|)) * Gx t i k) = 2 * Real.cosh (t*k) := by
      refine mul_right_cancel₀ hs ?_
      have h3 : (Real.exp (-(i * t * |k|)) * Gx t (i+1) k -
        Real.exp (-((i+1:ℕ) * t * |k|)) * Gx t i k) * Real.sinh (t*k) =
          2 * Real.cosh (t*k) * (Real.exp (-(i * t * |k|)) * Real.sinh ((i+1:ℕ) * (t*k)) -
            Real.exp (-((i+1:ℕ) * t * |k|)) * Real.sinh (i * (t*k))) := by
        linear_combination Real.exp (-(i * t * |k|)) * h1 - Real.exp (-((i+1:ℕ) * t * |k|)) * h2
      rw [h3]
      congr 1
      have h4 : ∀ y : ℝ, Real.exp (-(i * y)) * Real.sinh ((i+1:ℕ) * y) -
          Real.exp (-((i+1:ℕ) * y)) * Real.sinh (i * y) = Real.sinh y := fun y => by
        have e1 : ((i+1:ℕ):ℝ) * y = i * y + y := by push_cast; ring
        rw [e1, Real.sinh_eq, Real.sinh_eq, Real.sinh_eq, neg_add, Real.exp_add, Real.exp_add]
        have e2 : Real.exp (-(i*y)) * Real.exp (i*y) = 1 := by rw [← Real.exp_add]; simp
        linear_combination ((Real.exp y - Real.exp (-y))/2) * e2
      rcases le_total 0 k with h5 | h5
      · rw [abs_of_nonneg h5]
        have := h4 (t*k)
        rw [← this]; ring_nf
      · rw [abs_of_nonpos h5]
        have h6 := h4 (t*(-k))
        have e1 : ((i+1:ℕ):ℝ) * (t*k) = -(((i+1:ℕ):ℝ) * (t*(-k))) := by ring
        have e2 : (i:ℝ) * (t*k) = -((i:ℝ) * (t*(-k))) := by ring
        have e3 : t * k = -(t * (-k)) := by ring
        rw [e1, e2, Real.sinh_neg, Real.sinh_neg, e3, Real.sinh_neg, ← h6]
        rw [show (i:ℝ) * t * -k = i * (t * -k) by ring,
          show ((i+1:ℕ):ℝ) * t * -k = ((i+1:ℕ):ℝ) * (t * -k) by ring]
        ring
    rw [key]; field_simp

/-- Σ_{l=0}^i w_{i,l} e^{-(j-i+2l)a} = G_i e^{-ja}. -/
theorem exp_sum (t : ℝ) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (k : ℝ) :
    ∑ l ∈ range (i+1), (Scat.w i l : ℝ) * Real.exp (-((gap i j + 2*l : ℕ) * t * |k|)) =
      Gx t i k * Real.exp (-(j * t * |k|)) := by
  set y := t * |k| with hy
  have hG : Gx t i k = ∑ l ∈ range (i+1), (Scat.w i l : ℝ) * Real.cosh ((i - 2*l) * y) := by
    unfold Gx
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    rcases le_total 0 k with h | h
    · rw [hy, abs_of_nonneg h]
    · rw [hy, abs_of_nonpos h, ← Real.cosh_neg]; congr 1; ring
  have hr : ∑ l ∈ range (i+1), (Scat.w i l : ℝ) * Real.exp (-((i - 2*l) * y)) =
      ∑ l ∈ range (i+1), (Scat.w i l : ℝ) * Real.exp ((i - 2*l) * y) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun l hl => ?_
    have h1 := Finset.mem_range.1 hl
    have h2 : i + 1 - 1 - l = i - l := by omega
    have h3 : Scat.w i (i - l) = Scat.w i l := by unfold Scat.w; congr 1; simp only [eq_iff_iff]; omega
    rw [h2, h3, Nat.cast_sub (by omega)]
    congr 2; ring
  have h4 : ∑ l ∈ range (i+1), (Scat.w i l : ℝ) * Real.cosh ((i - 2*l) * y) =
      ∑ l ∈ range (i+1), (Scat.w i l : ℝ) * Real.exp ((i - 2*l) * y) := by
    have h5 : ∀ l, (Scat.w i l : ℝ) * Real.cosh ((i - 2*l) * y) = 1/2 * ((Scat.w i l : ℝ) *
        Real.exp ((i - 2*l) * y)) + 1/2 * ((Scat.w i l : ℝ) * Real.exp (-((i - 2*l) * y))) := fun l => by
      rw [Real.cosh_eq]; ring
    rw [Finset.sum_congr rfl fun l _ => h5 l, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hr]
    ring
  rw [hG, h4, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h6 : gap i j = j - i := by unfold gap; omega
  have h7 : Real.exp (-((gap i j + 2*l : ℕ) * t * |k|)) =
      Real.exp ((i - 2*l) * y) * Real.exp (-(j * t * |k|)) := by
    rw [← Real.exp_add, h6]
    congr 1
    rw [hy]
    push_cast [Nat.cast_sub hij]
    ring
  rw [h7]; ring

section
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- (7.9) from the transforms of the a_n. -/
theorem green_gen (M : Model X μ) {c : X → ℂ} (hc : Continuous c) (hb : ∀ x, ‖c x‖ ≤ 1) {t k : ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → ∫ x, c x * (M.a n x : ℂ) ∂μ = ((Real.exp (-(n * t * |k|)) : ℝ) : ℂ))
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    (if i = j then 1 else 0) + ∫ x, c x * (Bk M i j x : ℂ) ∂μ =
      ((Gx t i k * Real.exp (-(j * t * |k|)) : ℝ) : ℂ) := by
  have hm : min i j = i := min_eq_left hij
  have i1 : ∀ n, Integrable (fun x => c x * (a0 M n x : ℂ)) μ := fun n =>
    ((ker_a0 M n).int.ofReal).bdd_mul hc.aestronglyMeasurable (Eventually.of_forall hb)
  have e1 : ∀ x, c x * (Bk M i j x : ℂ) = ∑ l ∈ range (i+1), (Scat.w i l : ℂ) *
      (c x * (a0 M (gap i j + 2*l) x : ℂ)) := fun x => by
    rw [Bk_eq M hi (hi.trans hij), hm, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    push_cast; ring
  have e2 : ∀ n : ℕ, ∫ x, c x * (a0 M n x : ℂ) ∂μ =
      ((Real.exp (-(n * t * |k|)) : ℝ) : ℂ) - if n = 0 then 1 else 0 := fun n => by
    cases n with
    | zero => simp [a0_zero]
    | succ n =>
      rw [ite_eq_right (Nat.succ_ne_zero n), sub_zero, ← ha (n+1) (by omega)]
      simp only [a0_succ]
  simp only [e1]
  rw [integral_finsetSum _ fun l _ => (i1 _).const_mul _]
  simp only [integral_const_mul, e2, mul_sub]
  rw [Finset.sum_sub_distrib, ← exp_sum t hi hij k]
  have e3 : ∑ l ∈ range (i+1), (Scat.w i l : ℂ) * (if gap i j + 2*l = 0 then 1 else 0) =
      if i = j then 1 else 0 := by
    by_cases h : i = j
    · subst h
      rw [ite_eq_left rfl, show gap i i = 0 by unfold gap; omega,
        Finset.sum_eq_single 0 (fun l _ hl => by rw [ite_eq_right (by omega), mul_zero])
          (fun h => absurd (Finset.mem_range.2 (by omega)) h), Scat.w_zero]
      simp
    · rw [ite_eq_right h]
      exact Finset.sum_eq_zero fun l _ => by rw [ite_eq_right (by unfold gap; omega), mul_zero]
  rw [e3]
  push_cast
  ring

/-- (7.8), second identity: M(I - 𝒦ᵀ) = 1. -/
theorem Bk_rec_right (M : Model X μ) {i j : ℕ} (hj : 1 ≤ j) (x : X) : Bk M j (i+1) x =
    (conv μ M.S.s (Bk M j i) x + if i = j then M.S.s x else 0) +
      (conv μ M.S.s (Bk M j (i+2)) x + if i + 2 = j then M.S.s x else 0) := by
  rw [Bk_symm M j (i+1), Bk_symm M j i, Bk_symm M j (i+2)]
  exact Bk_rec M hj x

end

/-- (7.9), Δ = 1: δ_ij + B̂_ij = G_i â_j for i ≤ j and real k. -/
theorem green_line {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (k : ℝ) :
    (if i = j then 1 else 0) + ∫ x : ℝ, Complex.exp (k * x * Complex.I) * (Bk lineModel i j x : ℂ) =
      ((Gx 1 i k * Real.exp (-(j * |k|)) : ℝ) : ℂ) := by
  have h := green_gen lineModel (c := fun x : ℝ => Complex.exp (k * x * Complex.I)) (t := 1) (k := k)
    (by fun_prop) (fun x => by
      rw [show (k:ℂ) * x * Complex.I = ((k * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]) (fun n hn => ?_) hi hij
  · rwa [mul_one] at h
  · rw [mul_one]
    exact fourier_aLine (y := (n:ℝ)) (by exact_mod_cast hn) k

/-- (7.9), Δ > 1: δ_ij + B̂_ij = G_i â_j for i ≤ j and integer k. -/
theorem green_circle {Δ : ℝ} (hΔ : 1 < Δ) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (k : ℤ) :
    (if i = j then 1 else 0) + ∫ x : Circ, ek k x * (Bk (circleModel Δ hΔ) i j x : ℂ) =
      ((Gx (Real.arcosh Δ) i k * Real.exp (-(j * Real.arcosh Δ * |(k:ℝ)|)) : ℝ) : ℂ) :=
  green_gen (circleModel Δ hΔ) (continuous_ek k) (fun x => (norm_ek k x).le)
    (fun n hn => fourier_aCirc (mul_pos (by exact_mod_cast hn) (Real.arcosh_pos hΔ)) k) hi hij

end Axis

namespace Plane
variable {α : ℝ} {N : ℕ∞}

/-- (7.8), second identity, without the Dirac masses: M(I - 𝒦ᵀ) = Σ. -/
theorem B_rec_right (hL : IsLen α N) {i j : ℕ} (hi : 1 ≤ i) (hi2 : (i:ℕ∞) ≤ N) (h1 : 1 ≤ j)
    (h2 : (j:ℕ∞) ≤ N) (x : ℝ) :
    BR α i j x = KP α N (fun l => BR α i l) j x + (row α i).σ * Ker α N j i x := by
  have e : (fun l => BR α i l) = fun l => BR α l i := funext fun l => funext fun y => BR_symm α i l y
  rw [e, BR_symm]
  exact B_rec hL hi hi2 h1 h2 x

end Plane

#print axioms Raw.rawSite_line
#print axioms Raw.rawSite_circle
#print axioms Raw.rawSite_plane
#print axioms Axis.Gx_closed
#print axioms Axis.Gx_wronskian
#print axioms Axis.green_line
#print axioms Axis.green_circle
#print axioms Plane.B_rec_right
end XXZ.AnnalsGibbs.TBA
end
