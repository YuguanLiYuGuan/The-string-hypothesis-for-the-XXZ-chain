import AnnalsGibbs.ClaudeTBAGradC
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.PSeries

/-!
(5.2) of 09_segments.tex for Δ > 1: the weak derivatives and Δ V = 2πμ on the covering plane ℝ × ℝ of the cylinder.  The gradient
of the kernel is ½ cot(z/2), whose expansion Σ_k 1/(z-2πk) reduces the Laplacian for one source to the plane, one term for each of
the points θ' + 2πk + iv' over the source.  So the test function enters through its periodization.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Lim
open scoped LogQuad
open Axis

/-- The periodization (θ,v) ↦ Σ_k g(θ+2πk, v) of a function on the covering plane, as a function on the cylinder. -/
def pz (g : ℝ × ℝ → ℝ) (p : Circ × ℝ) : ℝ := periodize (fun s => g (s, p.2)) p.1

theorem pz_coe (g : ℝ × ℝ → ℝ) (θ v : ℝ) : pz g ((θ : Circ), v) = ∑' k : ℤ, g (θ + k * (2 * π), v) := rfl

namespace Grad

/-! ### One source on the cylinder -/

theorem ker_inl (x u t v : ℝ) : kerCyl (x : Circ) u (.inl ((t : Circ), v)) =
    Real.log ((Real.cosh (u - v) - Real.cos (x - t)) / 2) / 2 - (|v| / 2 - Real.log 2) := by
  change UCirc ((x - t : ℝ) : Circ) (u - v) - _ = _
  rw [UCirc_coe, USin_eq]

theorem dC₁_inl (x u t v : ℝ) : dC₁ (x : Circ) u (.inl ((t : Circ), v)) =
    Real.sin (x - t) / (2 * (Real.cosh (u - v) - Real.cos (x - t))) := Ang.kV_coe (x - t) (u - v)

theorem dC₂_inl (x u t v : ℝ) : dC₂ (x : Circ) u (.inl ((t : Circ), v)) =
    Real.sinh (u - v) / (2 * (Real.cosh (u - v) - Real.cos (x - t))) := kH_coe (x - t) (u - v)

section Source
variable {g : ℝ × ℝ → ℝ}

theorem src₁C (c : Cyl) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    ∫ q : ℝ × ℝ, kerCyl (q.1 : Circ) q.2 c * fderiv ℝ g q (1, 0) = -∫ q : ℝ × ℝ, dC₁ (q.1 : Circ) q.2 c * g q := by
  have i1 := unif_kC.cover.test_src (test_deriv (m := 0) hg (by norm_num) (1, 0)).continuous (hc.fderiv_apply ℝ _) c
  have i2 := unif_dC₁.cover.test_src hg.continuous hc c
  refine parts₁ (f := fun q => kerCyl (q.1 : Circ) q.2 c) (f' := fun q => dC₁ (q.1 : Circ) q.2 c) ?_ hg hc i1 i2
  rcases c with ⟨x', v⟩ | b
  · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x'
    filter_upwards [Measure.ae_ne volume v] with u hu
    have h1 : ∀ x : ℝ, 0 < Real.cosh (u - v) - Real.cos (x - t) := fun x => by
      have := Real.one_lt_cosh.2 (sub_ne_zero.2 hu)
      linarith [Real.cos_le_one (x - t)]
    change (∀ x : ℝ, HasDerivAt (fun x : ℝ => kerCyl (x : Circ) u (.inl ((t : Circ), v)))
      (dC₁ (x : Circ) u (.inl ((t : Circ), v))) x) ∧ Continuous fun x : ℝ => dC₁ (x : Circ) u (.inl ((t : Circ), v))
    simp only [ker_inl, dC₁_inl]
    constructor
    · intro x
      have h2 : HasDerivAt (fun x : ℝ => (Real.cosh (u - v) - Real.cos (x - t)) / 2) (Real.sin (x - t) / 2) x := by
        have h3 := ((((hasDerivAt_id x).sub_const t).cos).const_sub (Real.cosh (u - v))).div_const 2
        refine h3.congr_deriv ?_
        simp
      refine (((h2.log (div_pos (h1 x) two_pos).ne').div_const 2).sub_const _).congr_deriv ?_
      have := (h1 x).ne'
      field_simp
    · have h2 : Continuous fun x : ℝ => Real.sin (x - t) := by fun_prop
      have h3 : Continuous fun x : ℝ => 2 * (Real.cosh (u - v) - Real.cos (x - t)) := by fun_prop
      exact h2.div h3 fun x => (mul_pos two_pos (h1 x)).ne'
  · refine ae_of_all _ fun u => ?_
    cases b with
    | true => exact ⟨fun x => hasDerivAt_const x _, continuous_const⟩
    | false => exact ⟨fun x => hasDerivAt_const x _, continuous_const⟩

/-- Almost every vertical line of the cover misses the points over a source. -/
theorem ae_cos (t : ℝ) : ∀ᵐ x : ℝ, Real.cos (x - t) < 1 := by
  have h1 : (range fun n : ℤ => t + n * (2 * π)).Countable := countable_range _
  filter_upwards [h1.ae_notMem volume] with x hx
  refine lt_of_le_of_ne (Real.cos_le_one _) fun h => hx ?_
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h
  exact ⟨n, by simp only [hn]; ring⟩

theorem src₂C (c : Cyl) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    ∫ q : ℝ × ℝ, kerCyl (q.1 : Circ) q.2 c * fderiv ℝ g q (0, 1) = -∫ q : ℝ × ℝ, dC₂ (q.1 : Circ) q.2 c * g q := by
  have i1 := unif_kC.cover.test_src (test_deriv (m := 0) hg (by norm_num) (0, 1)).continuous (hc.fderiv_apply ℝ _) c
  have i2 := unif_dC₂.cover.test_src hg.continuous hc c
  refine parts₂ (f := fun q => kerCyl (q.1 : Circ) q.2 c) (f' := fun q => dC₂ (q.1 : Circ) q.2 c) ?_ hg hc i1 i2
  rcases c with ⟨x', v⟩ | b
  · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x'
    filter_upwards [ae_cos t] with x hx
    have h1 : ∀ u : ℝ, 0 < Real.cosh (u - v) - Real.cos (x - t) := fun u => by linarith [Real.one_le_cosh (u - v)]
    change (∀ u : ℝ, HasDerivAt (fun u : ℝ => kerCyl (x : Circ) u (.inl ((t : Circ), v)))
      (dC₂ (x : Circ) u (.inl ((t : Circ), v))) u) ∧ Continuous fun u : ℝ => dC₂ (x : Circ) u (.inl ((t : Circ), v))
    simp only [ker_inl, dC₂_inl]
    constructor
    · intro u
      have h2 : HasDerivAt (fun u : ℝ => (Real.cosh (u - v) - Real.cos (x - t)) / 2) (Real.sinh (u - v) / 2) u := by
        have h3 := ((((hasDerivAt_id u).sub_const v).cosh).sub_const (Real.cos (x - t))).div_const 2
        refine h3.congr_deriv ?_
        simp
      refine (((h2.log (div_pos (h1 u) two_pos).ne').div_const 2).sub_const _).congr_deriv ?_
      have := (h1 u).ne'
      field_simp
    · have h2 : Continuous fun u : ℝ => Real.sinh (u - v) := by fun_prop
      have h3 : Continuous fun u : ℝ => 2 * (Real.cosh (u - v) - Real.cos (x - t)) := by fun_prop
      exact h2.div h3 fun u => (mul_pos two_pos (h1 u)).ne'
  · refine ae_of_all _ fun x => ?_
    cases b with
    | true =>
      refine ⟨fun u => ?_, continuous_const⟩
      exact (hasDerivAt_neg u).div_const 2
    | false =>
      refine ⟨fun u => ?_, continuous_const⟩
      exact (hasDerivAt_id u).div_const 2

end Source

/-! ### The expansion of the gradient -/

/-- cot(z/2)/2 = (sin a - i sinh b)/(2(cosh b - cos a)) for z = a + ib. -/
theorem cot_half {a b : ℝ} (h : 0 < Real.cosh b - Real.cos a) : Complex.cot (((a:ℂ) + b * Complex.I) / 2) / 2 =
    ((Real.sin a / (2 * (Real.cosh b - Real.cos a)) : ℝ) : ℂ) -
      ((Real.sinh b / (2 * (Real.cosh b - Real.cos a)) : ℝ) : ℂ) * Complex.I := by
  have r1 := Real.sin_sq_add_cos_sq (a / 2)
  have r2 := Real.cosh_sq (b / 2)
  have a1 : Real.sin a = 2 * Real.sin (a / 2) * Real.cos (a / 2) := by rw [← Real.sin_two_mul]; congr 1; ring
  have a2 : Real.cos a = 2 * Real.cos (a / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; congr 1; ring
  have a3 : Real.sinh b = 2 * Real.sinh (b / 2) * Real.cosh (b / 2) := by rw [← Real.sinh_two_mul]; congr 1; ring
  have a4 : Real.cosh b = Real.cosh (b / 2) ^ 2 + Real.sinh (b / 2) ^ 2 := by rw [← Real.cosh_two_mul]; congr 1; ring
  have e : ((a:ℂ) + b * Complex.I) / 2 = ((a / 2 : ℝ) : ℂ) + ((b / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hs : Complex.sin (((a:ℂ) + b * Complex.I) / 2) =
      ((Real.sin (a / 2) : ℝ) : ℂ) * ((Real.cosh (b / 2) : ℝ) : ℂ) +
        ((Real.cos (a / 2) : ℝ) : ℂ) * ((Real.sinh (b / 2) : ℝ) : ℂ) * Complex.I := by
    rw [e, Complex.sin_add_mul_I, Complex.ofReal_sin, Complex.ofReal_cosh, Complex.ofReal_cos, Complex.ofReal_sinh]
  have hc : Complex.cos (((a:ℂ) + b * Complex.I) / 2) =
      ((Real.cos (a / 2) : ℝ) : ℂ) * ((Real.cosh (b / 2) : ℝ) : ℂ) -
        ((Real.sin (a / 2) : ℝ) : ℂ) * ((Real.sinh (b / 2) : ℝ) : ℂ) * Complex.I := by
    rw [e, Complex.cos_add_mul_I, Complex.ofReal_sin, Complex.ofReal_cosh, Complex.ofReal_cos, Complex.ofReal_sinh]
  rw [Complex.cot_eq_cos_div_sin, hs, hc, a1, a3]
  rw [a2, a4] at h ⊢
  generalize Real.sin (a / 2) = S at *
  generalize Real.cos (a / 2) = C at *
  generalize Real.sinh (b / 2) = Sh at *
  generalize Real.cosh (b / 2) = Ch at *
  clear a1 a2 a3 a4 hs hc e
  have hD : Ch ^ 2 + Sh ^ 2 - (2 * C ^ 2 - 1) = 2 * (S ^ 2 + Sh ^ 2) := by linear_combination r2 - 2 * r1
  rw [hD] at h ⊢
  have hD0 : 0 < S ^ 2 + Sh ^ 2 := by linarith
  have h0 : (S : ℂ) * Ch + C * Sh * Complex.I ≠ 0 := by
    intro h1
    have h2 := congrArg Complex.normSq h1
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.normSq_add_mul_I, map_zero] at h2
    have h3 : (S * Ch) ^ 2 + (C * Sh) ^ 2 = S ^ 2 + Sh ^ 2 := by linear_combination S ^ 2 * r2 + Sh ^ 2 * r1
    linarith
  have hDc : (S : ℂ) ^ 2 + (Sh : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hD0.ne'
  have r1c : (S : ℂ) ^ 2 + (C : ℂ) ^ 2 = 1 := by exact_mod_cast r1
  have r2c : (Ch : ℂ) ^ 2 = (Sh : ℂ) ^ 2 + 1 := by exact_mod_cast r2
  rw [div_div, div_eq_iff (mul_ne_zero h0 two_ne_zero)]
  push_cast
  field_simp
  linear_combination (-(S : ℂ) * Sh * Complex.I) * (r1c - r2c) + ((C : ℂ) * Ch * Sh ^ 2) * Complex.I_sq

/-- The point t + 2πk + iv over the source. -/
def srcP (t v : ℝ) (k : ℤ) : OnePoint ℂ := ((wL (t + k * (2 * π), v) : ℂ) : OnePoint ℂ)

theorem wL_sub_wL (q : ℝ × ℝ) (t v : ℝ) (k : ℤ) : wL q - wL (t + k * (2 * π), v) =
    ((q.1 - t : ℝ) : ℂ) + ((q.2 - v : ℝ) : ℂ) * Complex.I - (k * (2 * π) : ℝ) := by
  unfold wL; push_cast; ring

theorem dL₁_inv (q : ℝ × ℝ) (t v : ℝ) (k : ℤ) : dL₁ (wL q) (srcP t v k) =
    ((((q.1 - t : ℝ) : ℂ) + ((q.2 - v : ℝ) : ℂ) * Complex.I - (k * (2 * π) : ℝ))⁻¹).re := by
  change (wL q - wL (t + k * (2 * π), v)).re / ‖wL q - wL (t + k * (2 * π), v)‖ ^ 2 = _
  rw [Complex.inv_re, ← wL_sub_wL, Complex.normSq_eq_norm_sq]

theorem dL₂_inv (q : ℝ × ℝ) (t v : ℝ) (k : ℤ) : dL₂ (wL q) (srcP t v k) =
    -((((q.1 - t : ℝ) : ℂ) + ((q.2 - v : ℝ) : ℂ) * Complex.I - (k * (2 * π) : ℝ))⁻¹).im := by
  change (wL q - wL (t + k * (2 * π), v)).im / ‖wL q - wL (t + k * (2 * π), v)‖ ^ 2 = _
  rw [Complex.inv_im, ← wL_sub_wL, Complex.normSq_eq_norm_sq, neg_div, neg_neg]

/-- cot(z/2)/2 - 1/z = Σ_n (1/(z-2π(n+1)) + 1/(z+2π(n+1))) away from the real line. -/
theorem cot_sum {z : ℂ} (hz : z.im ≠ 0) :
    HasSum (fun n : ℕ => (z - (((n + 1 : ℤ) : ℝ) * (2 * π) : ℝ))⁻¹ + (z - (((-(n + 1) : ℤ) : ℝ) * (2 * π) : ℝ))⁻¹)
      (Complex.cot (z / 2) / 2 - z⁻¹) := by
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hx : z / (2 * π) ∈ Complex.integerComplement := by
    rintro ⟨n, hn⟩
    rw [eq_div_iff (mul_ne_zero two_ne_zero hp)] at hn
    apply hz
    rw [← hn]
    have : (n : ℂ) * (2 * π) = ((n * (2 * π) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_im]
  have h1 := (summable_cotTerm hx).hasSum
  rw [← cot_series_rep' hx] at h1
  have h2 := h1.mul_left (1 / (2 * (π : ℂ)))
  have e1 : 1 / (2 * (π : ℂ)) * (π * Complex.cot (π * (z / (2 * π))) - 1 / (z / (2 * π))) = Complex.cot (z / 2) / 2 - z⁻¹ := by
    rw [show (π : ℂ) * (z / (2 * π)) = z / 2 by field_simp]
    have hz0 : z ≠ 0 := by rintro rfl; exact hz rfl
    field_simp
  have e2 : ∀ w : ℂ, 1 / (2 * (π : ℂ)) * (1 / (z / (2 * π) - w)) = (z - w * (2 * π))⁻¹ := fun w => by
    rw [one_div_mul_one_div, one_div, mul_sub, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hp), mul_comm w]
  rw [e1] at h2
  refine h2.congr_fun ?_
  intro n
  rw [mul_add, e2, show z / (2 * π) + ((n : ℂ) + 1) = z / (2 * π) - (-((n : ℂ) + 1)) by ring, e2]
  push_cast
  ring_nf

/-- The n-th term is of order n^{-2}, uniformly in |z| ≤ ρ. -/
theorem pair_bound {z : ℂ} {M ρ : ℝ} (h : ‖z‖ ≤ ρ) (hM : 2 * ρ ≤ M) (h0 : 0 < M) :
    ‖(z - (M : ℂ))⁻¹ + (z - ((-M : ℝ) : ℂ))⁻¹‖ ≤ 8 * ρ / M ^ 2 := by
  have n1 : ‖(M : ℂ)‖ = M := by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]
  have h1 : M / 2 ≤ ‖z - (M : ℂ)‖ := by
    have := norm_sub_norm_le (M : ℂ) z
    rw [norm_sub_rev, n1] at this
    linarith
  have h2 : M / 2 ≤ ‖z - ((-M : ℝ) : ℂ)‖ := by
    have := norm_sub_norm_le ((-M : ℝ) : ℂ) z
    rw [norm_sub_rev, Complex.ofReal_neg, norm_neg, n1] at this
    push_cast
    linarith
  have h3 : 0 < M / 2 := by positivity
  have hρ : 0 ≤ ρ := (norm_nonneg z).trans h
  rw [inv_add_inv' (norm_pos_iff.1 (h3.trans_le h1)) (norm_pos_iff.1 (h3.trans_le h2)), norm_mul, norm_mul, norm_inv, norm_inv]
  have h4 : ‖z - (M : ℂ) + (z - ((-M : ℝ) : ℂ))‖ ≤ 2 * ρ := by
    rw [show z - (M : ℂ) + (z - ((-M : ℝ) : ℂ)) = 2 * z by push_cast; ring, norm_mul, Complex.norm_ofNat]
    linarith
  calc ‖z - (M : ℂ)‖⁻¹ * ‖z - (M : ℂ) + (z - ((-M : ℝ) : ℂ))‖ * ‖z - ((-M : ℝ) : ℂ)‖⁻¹
      ≤ (M / 2)⁻¹ * (2 * ρ) * (M / 2)⁻¹ := by gcongr
    _ = 8 * ρ / M ^ 2 := by field_simp; ring

/-! ### The Laplacian for one source -/

section SourceLapC
variable {g : ℝ × ℝ → ℝ}

/-- ∇g times the gradient of the kernel of the plane with the source t + 2πk + iv. -/
def tm (g : ℝ × ℝ → ℝ) (t v : ℝ) (k : ℤ) (q : ℝ × ℝ) : ℝ :=
  dL₁ (wL q) (srcP t v k) * fderiv ℝ g q (1, 0) + dL₂ (wL q) (srcP t v k) * fderiv ℝ g q (0, 1)

theorem tm_int (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (t v : ℝ) (k : ℤ) : Integrable (tm g t v k) :=
  (unif_dL₁.test_src (test_deriv (m := 0) hg (by norm_num) _).continuous (hc.fderiv_apply ℝ _) _).add
    (unif_dL₂.test_src (test_deriv (m := 0) hg (by norm_num) _).continuous (hc.fderiv_apply ℝ _) _)

theorem tm_eq (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (t v : ℝ) (k : ℤ) :
    ∫ q, tm g t v k q = -(2 * π * g (t + k * (2 * π), v)) := by
  have h := src_lap (srcP t v k) hg hc
  have e : (srcP t v k).elim 0 (fun w => g (w.re, w.im)) = g (t + k * (2 * π), v) := by
    change g ((wL (t + k * (2 * π), v)).re, (wL (t + k * (2 * π), v)).im) = _
    rw [wL_re]
    simp [wL]
  rw [e] at h
  exact h

/-- The pair n of the expansion at q. -/
def prC (t v : ℝ) (n : ℕ) (q : ℝ × ℝ) : ℂ :=
  (((q.1 - t : ℝ) : ℂ) + ((q.2 - v : ℝ) : ℂ) * Complex.I - (((n + 1 : ℤ) : ℝ) * (2 * π) : ℝ))⁻¹ +
    (((q.1 - t : ℝ) : ℂ) + ((q.2 - v : ℝ) : ℂ) * Complex.I - (((-(n + 1) : ℤ) : ℝ) * (2 * π) : ℝ))⁻¹

theorem tm_pair (g : ℝ × ℝ → ℝ) (t v : ℝ) (n : ℕ) (q : ℝ × ℝ) : tm g t v (n + 1) q + tm g t v (-(n + 1)) q =
    (prC t v n q).re * fderiv ℝ g q (1, 0) - (prC t v n q).im * fderiv ℝ g q (0, 1) := by
  unfold tm prC
  rw [dL₁_inv, dL₁_inv, dL₂_inv, dL₂_inv, Complex.add_re, Complex.add_im]
  ring

/-- The expansion of the gradient of the kernel on the cylinder at every point off the line of the source. -/
theorem tm_sum (g : ℝ × ℝ → ℝ) (t v : ℝ) {q : ℝ × ℝ} (hq : q.2 ≠ v) :
    HasSum (fun n : ℕ => tm g t v (n + 1) q + tm g t v (-(n + 1)) q)
      (dC₁ (q.1 : Circ) q.2 (.inl ((t : Circ), v)) * fderiv ℝ g q (1, 0) +
        dC₂ (q.1 : Circ) q.2 (.inl ((t : Circ), v)) * fderiv ℝ g q (0, 1) - tm g t v 0 q) := by
  have hz : (((q.1 - t : ℝ) : ℂ) + ((q.2 - v : ℝ) : ℂ) * Complex.I).im ≠ 0 := by
    have : (((q.1 - t : ℝ) : ℂ) + ((q.2 - v : ℝ) : ℂ) * Complex.I).im = q.2 - v := by simp
    rw [this]; exact sub_ne_zero.2 hq
  have hp : 0 < Real.cosh (q.2 - v) - Real.cos (q.1 - t) := by
    have := Real.one_lt_cosh.2 (sub_ne_zero.2 hq)
    linarith [Real.cos_le_one (q.1 - t)]
  have h1 := cot_sum hz
  rw [cot_half hp] at h1
  have h2 := ((Complex.hasSum_re h1).mul_right (fderiv ℝ g q (1, 0))).sub ((Complex.hasSum_im h1).mul_right (fderiv ℝ g q (0, 1)))
  have e0 : ∀ z : ℂ, z - (((0 : ℤ) : ℝ) * (2 * π) : ℝ) = z := fun z => by simp
  have e1 := dL₁_inv q t v 0
  have e2 := dL₂_inv q t v 0
  rw [e0] at e1 e2
  convert h2 using 1
  · funext n
    exact tm_pair g t v n q
  · unfold tm
    rw [e1, e2, dC₁_inl, dC₂_inl]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring

/-- The terms of the expansion are summable in L¹. -/
theorem tm_summable (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (t v : ℝ) :
    Summable fun n : ℕ => ∫ q, ‖tm g t v (n + 1) q + tm g t v (-(n + 1)) q‖ := by
  obtain ⟨R₁, h1, h1'⟩ := supp_box (hc.fderiv_apply ℝ ((1:ℝ), (0:ℝ)))
  obtain ⟨R₂, h2, h2'⟩ := supp_box (hc.fderiv_apply ℝ ((0:ℝ), (1:ℝ)))
  set R := max R₁ R₂ with hR
  have hR0 : 0 ≤ R := h1.trans (le_max_left _ _)
  have sub₁ : Icc (-R₁) R₁ ×ˢ Icc (-R₁) R₁ ⊆ Icc (-R) R ×ˢ Icc (-R) R := by
    have : Icc (-R₁) R₁ ⊆ Icc (-R) R := Icc_subset_Icc (neg_le_neg (le_max_left _ _)) (le_max_left _ _)
    exact prod_mono this this
  have sub₂ : Icc (-R₂) R₂ ×ˢ Icc (-R₂) R₂ ⊆ Icc (-R) R ×ˢ Icc (-R) R := by
    have : Icc (-R₂) R₂ ⊆ Icc (-R) R := Icc_subset_Icc (neg_le_neg (le_max_right _ _)) (le_max_right _ _)
    exact prod_mono this this
  set ρ : ℝ := (R + |t|) + (R + |v|) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set D : ℝ × ℝ → ℝ := fun q => |fderiv ℝ g q (1, 0)| + |fderiv ℝ g q (0, 1)| with hD
  have cD : Continuous D := ((test_deriv (m := 0) hg (by norm_num) _).continuous.abs).add
    (test_deriv (m := 0) hg (by norm_num) _).continuous.abs
  have iD : Integrable D := by
    refine cD.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (K := Icc (-R) R ×ˢ Icc (-R) R) (isCompact_Icc.prod isCompact_Icc) fun q hq => ?_)
    simp only [hD, h1' q fun h => hq (sub₁ h), h2' q fun h => hq (sub₂ h), abs_zero, add_zero]
  have key : ∀ n : ℕ, 2 * ρ ≤ (n + 1 : ℝ) * (2 * π) → ∀ q, ‖tm g t v (n + 1) q + tm g t v (-(n + 1)) q‖ ≤
      8 * ρ / ((n + 1 : ℝ) * (2 * π)) ^ 2 * D q := by
    intro n hn q
    by_cases hq : q ∈ Icc (-R) R ×ˢ Icc (-R) R
    · have b1 : ‖((q.1 - t : ℝ) : ℂ) + ((q.2 - v : ℝ) : ℂ) * Complex.I‖ ≤ ρ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        exact add_le_add ((abs_sub _ _).trans (add_le_add (abs_le.2 hq.1) le_rfl))
          ((abs_sub _ _).trans (add_le_add (abs_le.2 hq.2) le_rfl))
      have b2 := pair_bound b1 hn (by positivity)
      have b3 : prC t v n q = (((q.1 - t : ℝ) : ℂ) + ((q.2 - v : ℝ) : ℂ) * Complex.I - (((n + 1 : ℝ) * (2 * π) : ℝ) : ℂ))⁻¹ +
          (((q.1 - t : ℝ) : ℂ) + ((q.2 - v : ℝ) : ℂ) * Complex.I - ((-((n + 1 : ℝ) * (2 * π)) : ℝ) : ℂ))⁻¹ := by
        unfold prC; push_cast; ring_nf
      rw [← b3] at b2
      rw [tm_pair, Real.norm_eq_abs]
      calc |(prC t v n q).re * fderiv ℝ g q (1, 0) - (prC t v n q).im * fderiv ℝ g q (0, 1)|
          ≤ |(prC t v n q).re| * |fderiv ℝ g q (1, 0)| + |(prC t v n q).im| * |fderiv ℝ g q (0, 1)| := by
            rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
        _ ≤ ‖prC t v n q‖ * |fderiv ℝ g q (1, 0)| + ‖prC t v n q‖ * |fderiv ℝ g q (0, 1)| := by
            gcongr
            · exact Complex.abs_re_le_norm _
            · exact Complex.abs_im_le_norm _
        _ = ‖prC t v n q‖ * D q := by simp only [hD]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right b2 (by positivity)
    · have a1 := h1' q fun h => hq (sub₁ h)
      have a2 := h2' q fun h => hq (sub₂ h)
      rw [tm_pair, a1, a2, mul_zero, mul_zero, sub_zero, norm_zero]
      positivity
  have hs : Summable fun n : ℕ => 8 * ρ / ((n + 1 : ℝ) * (2 * π)) ^ 2 * ∫ q, D q := by
    have s1 := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine (s1.mul_left (8 * ρ / (2 * π) ^ 2 * ∫ q, D q)).congr fun n => ?_
    push_cast
    have := Real.pi_pos
    field_simp
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * ρ)
  filter_upwards [eventually_ge_atTop N] with n hn
  have h3 : 2 * ρ ≤ (n + 1 : ℝ) * (2 * π) := by
    have h4 : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h5 := Real.two_le_pi
    have h6 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  rw [Real.norm_of_nonneg (integral_nonneg fun q => norm_nonneg _), ← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun q => norm_nonneg _) (iD.const_mul _) (ae_of_all _ (key n h3))

/-- The values over a source form a finite sum. -/
theorem over_finite (hc : HasCompactSupport g) (t v : ℝ) : ∃ s : Finset ℤ, ∀ k ∉ s, g (t + k * (2 * π), v) = 0 := by
  obtain ⟨R, -, hR⟩ := supp_box hc
  obtain ⟨N, hN⟩ := exists_nat_ge (R + |t|)
  refine ⟨Finset.Icc (-(N:ℤ)) N, fun k hk => hR _ fun h => hk ?_⟩
  have h1 : |t + k * (2 * π)| ≤ R := abs_le.2 h.1
  have h2 : |(k:ℝ) * (2 * π)| ≤ R + |t| := by
    have := abs_sub (t + k * (2 * π)) t
    rw [add_sub_cancel_left] at this
    linarith
  have h3 : |(k:ℝ)| ≤ N := by
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at h2
    nlinarith [abs_nonneg (k:ℝ), Real.two_le_pi]
  have h4 : |k| ≤ (N:ℤ) := by exact_mod_cast h3
  exact Finset.mem_Icc.2 (abs_le.1 h4)

/-- The two ends do not contribute: the integral of ∂₂g is zero. -/
theorem int_d₂ (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) : ∫ q, fderiv ℝ g q (0, 1) = 0 := by
  have i1 : Integrable fun q : ℝ × ℝ => (1:ℝ) * fderiv ℝ g q (0, 1) := by
    simp only [one_mul]
    exact (test_deriv (m := 0) hg (by norm_num) _).continuous.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ _)
  have i2 : Integrable fun q : ℝ × ℝ => (0:ℝ) * g q := by simp
  have h := parts₂ (f := fun _ => 1) (f' := fun _ => 0) (g := g)
    (ae_of_all _ fun x => ⟨fun u => hasDerivAt_const u _, continuous_const⟩) hg hc i1 i2
  simpa using h

/-- One source on the cylinder: ∫ (∂₁𝓛 ∂₁g + ∂₂𝓛 ∂₂g) over the covering plane is -2π Σ_k g(θ'+2πk, v'), and zero for the ends. -/
theorem src_lapC (c : Cyl) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    ∫ q : ℝ × ℝ, (dC₁ (q.1 : Circ) q.2 c * fderiv ℝ g q (1, 0) + dC₂ (q.1 : Circ) q.2 c * fderiv ℝ g q (0, 1)) =
      -(2 * π * Sum.elim (pz g) (fun _ => 0) c) := by
  have i0 : Integrable fun q : ℝ × ℝ =>
      dC₁ (q.1 : Circ) q.2 c * fderiv ℝ g q (1, 0) + dC₂ (q.1 : Circ) q.2 c * fderiv ℝ g q (0, 1) :=
    (unif_dC₁.cover.test_src (test_deriv (m := 0) hg (by norm_num) _).continuous (hc.fderiv_apply ℝ _) c).add
      (unif_dC₂.cover.test_src (test_deriv (m := 0) hg (by norm_num) _).continuous (hc.fderiv_apply ℝ _) c)
  rcases c with ⟨x', v⟩ | b
  · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x'
    change ∫ q : ℝ × ℝ, (dC₁ (q.1 : Circ) q.2 (.inl ((t : Circ), v)) * fderiv ℝ g q (1, 0) +
      dC₂ (q.1 : Circ) q.2 (.inl ((t : Circ), v)) * fderiv ℝ g q (0, 1)) = -(2 * π * pz g ((t : Circ), v))
    change Integrable (fun q : ℝ × ℝ => dC₁ (q.1 : Circ) q.2 (.inl ((t : Circ), v)) * fderiv ℝ g q (1, 0) +
      dC₂ (q.1 : Circ) q.2 (.inl ((t : Circ), v)) * fderiv ℝ g q (0, 1)) at i0
    have hF := hasSum_integral_of_summable_integral_norm
      (fun n : ℕ => (tm_int hg hc t v (n + 1)).add (tm_int hg hc t v (-(n + 1)))) (tm_summable hg hc t v)
    have hae : ∀ᵐ q : ℝ × ℝ, ∑' n : ℕ, (tm g t v (n + 1) + tm g t v (-(n + 1))) q =
        dC₁ (q.1 : Circ) q.2 (.inl ((t : Circ), v)) * fderiv ℝ g q (1, 0) +
          dC₂ (q.1 : Circ) q.2 (.inl ((t : Circ), v)) * fderiv ℝ g q (0, 1) - tm g t v 0 q := by
      have h1 : ∀ᵐ q : ℝ × ℝ, q.2 ≠ v := Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume v)
      filter_upwards [h1] with q hq using (tm_sum g t v hq).tsum_eq
    rw [integral_congr_ae hae, integral_sub i0 (tm_int hg hc t v 0), tm_eq hg hc] at hF
    obtain ⟨s, hs⟩ := over_finite hc t v
    have hf : Summable fun k : ℤ => -(2 * π * g (t + k * (2 * π), v)) :=
      summable_of_ne_finset_zero (s := s) fun k hk => by rw [hs k hk, mul_zero, neg_zero]
    have j1 : Summable fun n : ℕ => -(2 * π * g (t + ((n + 1 : ℤ) : ℝ) * (2 * π), v)) :=
      hf.comp_injective (i := fun n : ℕ => (n + 1 : ℤ)) fun a b h => by simpa using h
    have j2 : Summable fun n : ℕ => -(2 * π * g (t + ((-(n + 1) : ℤ) : ℝ) * (2 * π), v)) :=
      hf.comp_injective (i := fun n : ℕ => (-(n + 1) : ℤ)) fun a b h => by simpa using h
    have h2 := tsum_of_add_one_of_neg_add_one (f := fun k : ℤ => -(2 * π * g (t + k * (2 * π), v))) j1 j2
    have h3 : ∀ n : ℕ, ∫ q, (tm g t v (n + 1) + tm g t v (-(n + 1))) q =
        -(2 * π * g (t + ((n + 1 : ℤ) : ℝ) * (2 * π), v)) + -(2 * π * g (t + ((-(n + 1) : ℤ) : ℝ) * (2 * π), v)) := fun n => by
      have h4 := integral_add (tm_int hg hc t v (n + 1)) (tm_int hg hc t v (-(n + 1)))
      rw [tm_eq hg hc, tm_eq hg hc] at h4
      exact h4
    have h5 := hF.tsum_eq
    simp only [h3] at h5
    rw [j1.tsum_add j2] at h5
    rw [pz_coe, ← tsum_mul_left, ← tsum_neg]
    linarith
  · cases b with
    | true =>
      change ∫ q : ℝ × ℝ, (0 * fderiv ℝ g q (1, 0) + -1 / 2 * fderiv ℝ g q (0, 1)) = -(2 * π * 0)
      simp only [zero_mul, zero_add, integral_const_mul, int_d₂ hg hc, mul_zero, neg_zero]
    | false =>
      change ∫ q : ℝ × ℝ, (0 * fderiv ℝ g q (1, 0) + 1 / 2 * fderiv ℝ g q (0, 1)) = -(2 * π * 0)
      simp only [zero_mul, zero_add, integral_const_mul, int_d₂ hg hc, mul_zero, neg_zero]

end SourceLapC
end Grad

/-- **(5.2) for Δ > 1, weak derivatives.**  On the covering plane of the cylinder the integrals of the gradient kernels are the
weak first derivatives of the potential. -/
theorem weak_circ (μ : Measure Cyl) [IsFiniteMeasure μ] {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    ∫ q : ℝ × ℝ, VC μ (q.1 : Circ) q.2 * fderiv ℝ g q (1, 0) = -∫ q : ℝ × ℝ, gC₁ μ (q.1 : Circ) q.2 * g q ∧
      ∫ q : ℝ × ℝ, VC μ (q.1 : Circ) q.2 * fderiv ℝ g q (0, 1) = -∫ q : ℝ × ℝ, gC₂ μ (q.1 : Circ) q.2 * g q :=
  ⟨Grad.weak_of_source Grad.unif_kC.cover Grad.unif_dC₁.cover (Grad.test_deriv (m := 0) hg (by norm_num) _).continuous
      (hc.fderiv_apply ℝ _) hg.continuous hc (fun c => Grad.src₁C c hg hc) μ,
    Grad.weak_of_source Grad.unif_kC.cover Grad.unif_dC₂.cover (Grad.test_deriv (m := 0) hg (by norm_num) _).continuous
      (hc.fderiv_apply ℝ _) hg.continuous hc (fun c => Grad.src₂C c hg hc) μ⟩

/-- **(5.2) for Δ > 1, the Laplacian.**  Δ V = 2πμ on the cylinder in the sense of distributions, tested on the covering plane:
the test function g enters on the right through its periodization, and the masses at the two ends do not contribute. -/
theorem lap_circ (μ : Measure Cyl) [IsFiniteMeasure μ] {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) :
    Integrable (fun c : Cyl => Sum.elim (pz g) (fun _ => 0) c) μ ∧
      ∫ q : ℝ × ℝ, VC μ (q.1 : Circ) q.2 * lap g q = 2 * π * ∫ c : Cyl, Sum.elim (pz g) (fun _ => 0) c ∂μ :=
  Grad.lap_of_source Grad.unif_kC.cover Grad.unif_dC₁.cover Grad.unif_dC₂.cover (fun c _ h1 h2 => Grad.src₁C c h1 h2)
    (fun c _ h1 h2 => Grad.src₂C c h1 h2) hg hc (fun c => Grad.src_lapC c (hg.of_le (by norm_num)) hc) μ

/-- The potential on the cylinder and both components of its gradient, lifted to the covering plane, are in L^p on every square,
1 ≤ p < 2. -/
theorem memLp_cover (μ : Measure Cyl) [IsFiniteMeasure μ] {p : ℝ} (hp : 1 ≤ p) (hp2 : p < 2) (R : ℝ) :
    ∫⁻ q, ENNReal.ofReal |VC μ (q.1 : Circ) q.2| ^ p ∂(box R) < ⊤ ∧
      ∫⁻ q, ENNReal.ofReal |gC₁ μ (q.1 : Circ) q.2| ^ p ∂(box R) < ⊤ ∧
      ∫⁻ q, ENNReal.ofReal |gC₂ μ (q.1 : Circ) q.2| ^ p ∂(box R) < ⊤ :=
  ⟨(Grad.unif_kC.cover.pot_ne μ hp hp2 R).lt_top, (Grad.unif_dC₁.cover.pot_ne μ hp hp2 R).lt_top,
    (Grad.unif_dC₂.cover.pot_ne μ hp hp2 R).lt_top⟩

#print axioms weak_circ
#print axioms lap_circ
#print axioms memLp_cover

end XXZ.AnnalsGibbs.TBA.Lim
