import AnnalsGibbs.ClaudeTBAGreen
import Mathlib.Algebra.Order.Chebyshev

/-!
The quadratic form of 𝒦 on L², (4.26), its coercivity on a fixed table, and the derivative of
h_{J_*} with respect to the field in (4.23).
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Classical ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Plane

/-! ### Pairings of square integrable functions -/

section Pairing
variable {k f g : ℝ → ℝ} (h : Half k) (hf : MemLp f 2) (hg : MemLp g 2)
include h hf hg

theorem Half.joint : Integrable (Function.uncurry fun x y => f x * (k (x - y) * g y))
    ((volume : Measure ℝ).prod volume) := by
  have a1 : Integrable (fun p : ℝ × ℝ => g p.2 ^ 2 * k (p.1 - p.2)) (volume.prod volume) :=
    hg.integrable_sq.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) h.den.int
  have a2 : Integrable (fun p : ℝ × ℝ => f p.2 ^ 2 * k (p.1 - p.2)) (volume.prod volume) :=
    hf.integrable_sq.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) h.den.int
  have a3 : Integrable (fun p : ℝ × ℝ => f p.1 ^ 2 * k (p.2 - p.1)) (volume.prod volume) := a2.swap
  refine (a1.add a3).mono' ?_ (Eventually.of_forall fun p => ?_)
  · exact hf.aestronglyMeasurable.comp_fst.mul (((h.den.cont.comp
      (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 - p.2)).aestronglyMeasurable).mul
        hg.aestronglyMeasurable.comp_snd)
  · obtain ⟨x, y⟩ := p
    change ‖f x * (k (x - y) * g y)‖ ≤ g y ^ 2 * k (x - y) + f x ^ 2 * k (y - x)
    have e : k (y - x) = k (x - y) := by rw [← h.even, neg_sub]
    have hk := h.den.nonneg (x - y)
    rw [e, norm_mul, norm_mul, Real.norm_of_nonneg hk, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : 0 ≤ k (x - y) * ((|f x| - |g y|) ^ 2 + |f x| ^ 2 + |g y| ^ 2) := by positivity
    rw [← sq_abs (f x), ← sq_abs (g y)]
    nlinarith

theorem Half.pair_int : Integrable fun x => f x * conv k g x := by
  refine (h.joint hf hg).integral_prod_left.congr (Eventually.of_forall fun x => ?_)
  change ∫ y, f x * (k (x - y) * g y) = f x * conv k g x
  rw [integral_const_mul]; rfl

/-- ⟨f, k*g⟩ = ⟨g, k*f⟩. -/
theorem Half.pair_symm : ∫ x, f x * conv k g x = ∫ x, g x * conv k f x := by
  have e1 : ∫ x, f x * conv k g x = ∫ x, ∫ y, f x * (k (x - y) * g y) :=
    integral_congr_ae (Eventually.of_forall fun x => by
      change f x * conv k g x = ∫ y, f x * (k (x - y) * g y)
      rw [integral_const_mul]; rfl)
  rw [e1, integral_integral_swap (h.joint hf hg)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change ∫ x, f x * (k (x - y) * g y) = g y * conv k f y
  unfold conv
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e : k (y - x) = k (x - y) := by rw [← h.even, neg_sub]
  change f x * (k (x - y) * g y) = g y * (k (y - x) * f x)
  rw [e]; ring

/-- Pointwise Young inequality. -/
theorem Half.young_pt {t : ℝ} (ht : 0 < t) (x : ℝ) :
    f x * conv k g x ≤ t * f x ^ 2 / 4 + t⁻¹ / 2 * conv k (fun y => g y ^ 2) x := by
  have hg2 : Integrable fun y => g y ^ 2 := hg.integrable_sq
  have hs : ∫ y, k (x - y) = 1/2 := by rw [integral_sub_left_eq_self k volume x, h.half]
  have i1 : Integrable fun y => k (x - y) := h.den.int.comp_sub_left x
  have i2 : Integrable fun y => k (x - y) * g y ^ 2 :=
    LL.integrable h.den (LL.of_one (memLp_one_iff_integrable.2 hg2)) x
  have i3 : Integrable fun y => k (x - y) * g y := LL.integrable h.den (LL.of_two hg) x
  have e : t * f x ^ 2 / 4 + t⁻¹ / 2 * conv k (fun y => g y ^ 2) x =
      ∫ y, (t * f x ^ 2 / 2 * k (x - y) + t⁻¹ / 2 * (k (x - y) * g y ^ 2)) := by
    rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, hs]
    unfold conv; ring
  have e' : f x * conv k g x = ∫ y, f x * (k (x - y) * g y) := (integral_const_mul _ _).symm
  rw [e, e']
  refine integral_mono (i3.const_mul _) ((i1.const_mul _).add (i2.const_mul _)) fun y => ?_
  have hk := h.den.nonneg (x - y)
  have h1 : 0 ≤ t⁻¹ * (t * f x - g y) ^ 2 := by positivity
  have h2 : t⁻¹ * (t * f x - g y) ^ 2 = t * f x ^ 2 - 2 * (f x * g y) + t⁻¹ * g y ^ 2 := by
    field_simp; ring
  have h3 : f x * g y ≤ t * f x ^ 2 / 2 + t⁻¹ / 2 * g y ^ 2 := by linarith
  calc f x * (k (x - y) * g y) = k (x - y) * (f x * g y) := by ring
    _ ≤ k (x - y) * (t * f x ^ 2 / 2 + t⁻¹ / 2 * g y ^ 2) := mul_le_mul_of_nonneg_left h3 hk
    _ = _ := by ring

theorem Half.young {t : ℝ} (ht : 0 < t) :
    ∫ x, f x * conv k g x ≤ (t * ∫ x, f x ^ 2) / 4 + (t⁻¹ * ∫ x, g x ^ 2) / 4 := by
  have hg2 : Integrable fun y => g y ^ 2 := hg.integrable_sq
  have j1 : Integrable fun x => t * f x ^ 2 / 4 := (hf.integrable_sq.const_mul t).div_const 4
  have j2 : Integrable fun x => t⁻¹ / 2 * conv k (fun y => g y ^ 2) x := (h.int_conv hg2).const_mul _
  have e : ∫ x, (t * f x ^ 2 / 4 + t⁻¹ / 2 * conv k (fun y => g y ^ 2) x) =
      (t * ∫ x, f x ^ 2) / 4 + (t⁻¹ * ∫ x, g x ^ 2) / 4 := by
    rw [integral_add j1 j2, integral_const_mul, h.integral_conv hg2, integral_div, integral_const_mul]
    ring
  rw [← e]
  exact integral_mono (h.pair_int hf hg) (j1.add j2) (h.young_pt hf hg ht)

end Pairing

/-- Optimization over the parameter in Young's inequality. -/
theorem le_of_young {P F G : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G)
    (h : ∀ t : ℝ, 0 < t → P ≤ (t * F) / 4 + (t⁻¹ * G) / 4) : P ≤ 1/2 * (√F * √G) := by
  rcases le_or_gt P 0 with hP | hP
  · exact hP.trans (by positivity)
  have h1 : ∀ x : ℝ, 0 ≤ F * (x * x) + (-(4*P)) * x + G := by
    intro x
    rcases le_or_gt x 0 with hx | hx
    · have : 0 ≤ F * (x * x) := mul_nonneg hF (mul_self_nonneg x)
      nlinarith [mul_nonneg hP.le (neg_nonneg.2 hx)]
    · have h2 := mul_le_mul_of_nonneg_left (h x hx) hx.le
      have h3 : x * ((x * F) / 4 + (x⁻¹ * G) / 4) = (F * (x * x)) / 4 + G / 4 := by field_simp
      rw [h3] at h2
      linarith
  have h4 := discrim_le_zero h1
  unfold discrim at h4
  have h5 : P ^ 2 ≤ (1/2 * (√F * √G)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hF, Real.sq_sqrt hG]; nlinarith
  exact (sq_le_sq₀ hP.le (by positivity)).1 h5

/-! ### The form -/

/-- The L² norm of a complex function on the line. -/
def nrm (f : ℝ → ℂ) : ℝ := √(∫ x, ‖f x‖ ^ 2)

theorem nrm_nonneg (f : ℝ → ℂ) : 0 ≤ nrm f := Real.sqrt_nonneg _

theorem nrm_sq (f : ℝ → ℂ) : nrm f ^ 2 = ∫ x, ‖f x‖ ^ 2 :=
  Real.sq_sqrt (integral_nonneg fun x => by positivity)

/-- nrm is the L² norm. -/
theorem nrm_eq {f : ℝ → ℂ} (hf : MemLp f 2) : nrm f = (eLpNorm f 2 volume).toReal := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), ENNReal.toReal_ofReal (by positivity)]
  unfold nrm
  rw [Real.sqrt_eq_rpow]
  norm_num

theorem memLp_re {f : ℝ → ℂ} (hf : MemLp f 2) : MemLp (fun x => (f x).re) 2 := hf.re
theorem memLp_im {f : ℝ → ℂ} (hf : MemLp f 2) : MemLp (fun x => (f x).im) 2 := hf.im

theorem nrm_split {f : ℝ → ℂ} (hf : MemLp f 2) :
    nrm f ^ 2 = (∫ x, (f x).re ^ 2) + ∫ x, (f x).im ^ 2 := by
  rw [nrm_sq, ← integral_add (memLp_re hf).integrable_sq (memLp_im hf).integrable_sq]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change ‖f x‖ ^ 2 = (f x).re ^ 2 + (f x).im ^ 2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- The pairing re ⟨f, k*g⟩ of complex functions with a real kernel. -/
def cpair (k : ℝ → ℝ) (f g : ℝ → ℂ) : ℝ :=
  (∫ x, (f x).re * conv k (fun y => (g y).re) x) + ∫ x, (f x).im * conv k (fun y => (g y).im) x

theorem cpair_symm {k : ℝ → ℝ} (h : Half k) {f g : ℝ → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    cpair k f g = cpair k g f := by
  unfold cpair
  rw [h.pair_symm (memLp_re hf) (memLp_re hg), h.pair_symm (memLp_im hf) (memLp_im hg)]

/-- re ⟨f, k*g⟩ ≤ ½ ‖f‖ ‖g‖ for a positive even kernel of mass ½. -/
theorem cpair_le {k : ℝ → ℝ} (h : Half k) {f g : ℝ → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    cpair k f g ≤ 1/2 * (nrm f * nrm g) := by
  refine le_of_young (integral_nonneg fun x => by positivity) (integral_nonneg fun x => by positivity)
    fun t ht => ?_
  have h1 := h.young (memLp_re hf) (memLp_re hg) ht
  have h2 := h.young (memLp_im hf) (memLp_im hg) ht
  rw [← nrm_sq f, ← nrm_sq g, nrm_split hf, nrm_split hg]
  unfold cpair
  have h3 := add_le_add h1 h2
  refine h3.trans (le_of_eq ?_)
  ring

/-- 𝒦 on complex functions, acting on real and imaginary parts. -/
def KPc (α : ℝ) (N : ℕ∞) (Y : ℕ → ℝ → ℂ) (j : ℕ) (x : ℝ) : ℂ :=
  ⟨KP α N (fun i y => (Y i y).re) j x, KP α N (fun i y => (Y i y).im) j x⟩

/-- m_j = 1 in ordinary rows and 2 in the terminal row. -/
def mr (α : ℝ) (j : ℕ) : ℝ := if (row α j).d = 0 then 2 else 1

/-- ⟨Y, (B - 𝒦) Y⟩ with B = diag(1/m_j) on a table with J rows. -/
def formB (α : ℝ) (J : ℕ) (Y : ℕ → ℝ → ℂ) : ℂ :=
  ∑ j ∈ Finset.range J, ∫ x, conj (Y (j+1) x) * (((1 / mr α (j+1) : ℝ) : ℂ) * Y (j+1) x - KPc α J Y (j+1) x)

/-- Row j+1 is the first row of a run if j = 0 or the triples are interchanged after row j. -/
def Starts (α : ℝ) (j : ℕ) : Prop := j = 0 ∨ (row α j).sw

/-- The right side of (4.26), row by row. -/
def gapSum (α : ℝ) (J : ℕ) (Y : ℕ → ℝ → ℂ) : ℝ :=
  1/2 * ∑ j ∈ Finset.range J, if Starts α j then nrm (Y (j+1)) ^ 2
    else (nrm (Y j) - nrm (Y (j+1))) ^ 2

section Form
variable {α : ℝ} {J : ℕ} {Y : ℕ → ℝ → ℂ}

/-- A row of 𝒦 paired with a square integrable function. -/
theorem KP_pair {N : ℕ∞} (hL : IsLen α N) {φ : ℕ → ℝ → ℝ} (hφ : ∀ j, MemLp (φ j) 2) {f : ℝ → ℝ}
    (hf : MemLp f 2) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) :
    Integrable (fun x => f x * KP α N φ j x) ∧ ∫ x, f x * KP α N φ j x =
      (if 2 ≤ j then (row α j).σ * (row α (j-1)).σ * ∫ x, f x * conv (sP (row α j).c) (φ (j-1)) x else 0) +
      (if (j:ℕ∞) < N then ∫ x, f x * conv (sP (row α (j+1)).c) (φ (j+1)) x else 0) +
      (if (row α j).sw then ∫ x, f x * conv (dP (row α j).c (row α j).d) (φ j) x else 0) := by
  have hc := hL.c_pos h1 h2
  have aux : ∀ (p : Prop) [Decidable p] (c : ℝ) (k g : ℝ → ℝ), (p → Half k) → MemLp g 2 →
      Integrable (fun x => if p then c * (f x * conv k g x) else 0) ∧
        ∫ x, (if p then c * (f x * conv k g x) else 0) = if p then c * ∫ x, f x * conv k g x else 0 := by
    intro p _ c k g hk hg
    by_cases hp : p
    · simp only [ite_eq_left hp]
      exact ⟨((hk hp).pair_int hf hg).const_mul c, integral_const_mul _ _⟩
    · simp only [ite_eq_right hp]
      exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
  obtain ⟨a1, b1⟩ := aux (2 ≤ j) ((row α j).σ * (row α (j-1)).σ) (sP (row α j).c) (φ (j-1))
    (fun _ => half_sP hc) (hφ _)
  obtain ⟨a2, b2⟩ := aux ((j:ℕ∞) < N) 1 (sP (row α (j+1)).c) (φ (j+1))
    (fun h3 => half_sP (hL.c_pos (by omega) (hL.succ_le h3))) (hφ _)
  obtain ⟨a3, b3⟩ := aux (row α j).sw 1 (dP (row α j).c (row α j).d) (φ j)
    (fun h3 => half_dP hc h3.1) (hφ _)
  have e : ∀ x, f x * KP α N φ j x =
      (if 2 ≤ j then (row α j).σ * (row α (j-1)).σ * (f x * conv (sP (row α j).c) (φ (j-1)) x) else 0) +
      (if (j:ℕ∞) < N then 1 * (f x * conv (sP (row α (j+1)).c) (φ (j+1)) x) else 0) +
      (if (row α j).sw then 1 * (f x * conv (dP (row α j).c (row α j).d) (φ j) x) else 0) := by
    intro x; unfold KP; split_ifs <;> ring
  obtain ⟨c1, c2⟩ := three e ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩
  exact ⟨c1, by rw [c2]; simp only [one_mul]⟩

/-- The real part of a row of the form. -/
theorem row_form (hL : IsLen α J) (hY : ∀ j, MemLp (Y j) 2) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) :
    (∫ x, conj (Y j x) * (((1 / mr α j : ℝ) : ℂ) * Y j x - KPc α J Y j x)).re =
      1 / mr α j * nrm (Y j) ^ 2 -
      ((if 2 ≤ j then (row α j).σ * (row α (j-1)).σ * cpair (sP (row α j).c) (Y j) (Y (j-1)) else 0) +
      (if j < J then cpair (sP (row α (j+1)).c) (Y j) (Y (j+1)) else 0) +
      (if (row α j).sw then cpair (dP (row α j).c (row α j).d) (Y j) (Y j) else 0)) := by
  have h2' : (j:ℕ∞) ≤ (J:ℕ∞) := by exact_mod_cast h2
  obtain ⟨a1, b1⟩ := KP_pair hL (fun i => memLp_re (hY i)) (memLp_re (hY j)) h1 h2'
  obtain ⟨a2, b2⟩ := KP_pair hL (fun i => memLp_im (hY i)) (memLp_im (hY j)) h1 h2'
  have c1 := (memLp_re (hY j)).integrable_sq
  have c2 := (memLp_im (hY j)).integrable_sq
  -- real and imaginary parts of the integrand
  have hre : ∀ x, (conj (Y j x) * (((1 / mr α j : ℝ) : ℂ) * Y j x - KPc α J Y j x)).re =
      (1 / mr α j * (Y j x).re ^ 2 - (Y j x).re * KP α J (fun i y => (Y i y).re) j x) +
      (1 / mr α j * (Y j x).im ^ 2 - (Y j x).im * KP α J (fun i y => (Y i y).im) j x) := by
    intro x
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    change _ * (_ - KP α J (fun i y => (Y i y).re) j x) - _ * (_ - KP α J (fun i y => (Y i y).im) j x) = _
    ring
  have him : ∀ x, (conj (Y j x) * (((1 / mr α j : ℝ) : ℂ) * Y j x - KPc α J Y j x)).im =
      (Y j x).im * KP α J (fun i y => (Y i y).re) j x - (Y j x).re * KP α J (fun i y => (Y i y).im) j x := by
    intro x
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    change _ * (_ - KP α J (fun i y => (Y i y).im) j x) + _ * (_ - KP α J (fun i y => (Y i y).re) j x) = _
    ring
  have d1 : Integrable fun x => 1 / mr α j * (Y j x).re ^ 2 -
      (Y j x).re * KP α J (fun i y => (Y i y).re) j x := (c1.const_mul (1 / mr α j)).sub a1
  have d2 : Integrable fun x => 1 / mr α j * (Y j x).im ^ 2 -
      (Y j x).im * KP α J (fun i y => (Y i y).im) j x := (c2.const_mul (1 / mr α j)).sub a2
  have a3 := (KP_pair hL (fun i => memLp_re (hY i)) (memLp_im (hY j)) h1 h2').1
  have a4 := (KP_pair hL (fun i => memLp_im (hY i)) (memLp_re (hY j)) h1 h2').1
  have hI : Integrable fun x => conj (Y j x) * (((1 / mr α j : ℝ) : ℂ) * Y j x - KPc α J Y j x) := by
    have e1 : Integrable fun x => (((conj (Y j x) * (((1 / mr α j : ℝ) : ℂ) * Y j x - KPc α J Y j x)).re : ℝ) : ℂ) :=
      ((d1.add d2).congr (Eventually.of_forall fun x => (hre x).symm)).ofReal
    have e2 : Integrable fun x => (((conj (Y j x) * (((1 / mr α j : ℝ) : ℂ) * Y j x - KPc α J Y j x)).im : ℝ) : ℂ) :=
      ((a3.sub a4).congr (Eventually.of_forall fun x => (him x).symm)).ofReal
    refine (e1.add (e2.mul_const Complex.I)).congr (Eventually.of_forall fun x => ?_)
    exact Complex.re_add_im _
  have e3 : (∫ x, conj (Y j x) * (((1 / mr α j : ℝ) : ℂ) * Y j x - KPc α J Y j x)).re =
      ∫ x, (conj (Y j x) * (((1 / mr α j : ℝ) : ℂ) * Y j x - KPc α J Y j x)).re := (integral_re hI).symm
  rw [e3, integral_congr_ae (Eventually.of_forall hre)]
  have e4 : ∫ x, ((1 / mr α j * (Y j x).re ^ 2 - (Y j x).re * KP α J (fun i y => (Y i y).re) j x) +
      (1 / mr α j * (Y j x).im ^ 2 - (Y j x).im * KP α J (fun i y => (Y i y).im) j x)) =
      1 / mr α j * nrm (Y j) ^ 2 - ((∫ x, (Y j x).re * KP α J (fun i y => (Y i y).re) j x) +
        ∫ x, (Y j x).im * KP α J (fun i y => (Y i y).im) j x) := by
    rw [integral_add d1 d2, integral_sub (c1.const_mul _) a1, integral_sub (c2.const_mul _) a2,
      integral_const_mul, integral_const_mul, nrm_split (hY j)]
    ring
  rw [e4, b1, b2]
  have hJ : ((j:ℕ∞) < (J:ℕ∞)) ↔ j < J := by exact_mod_cast Iff.rfl
  simp only [hJ]
  unfold cpair
  split_ifs <;> ring

/-- The estimate for sequences of norms: P_j pairs row j with row j-1 and D_j is the diagonal
term at an interchange. -/
theorem gap_seq (h : Complete α J) (n P D : ℕ → ℝ)
    (hP : ∀ j, 2 ≤ j → j ≤ J → P j ≤ 1/2 * (n j * n (j-1)))
    (hD : ∀ j, 1 ≤ j → j ≤ J → (row α j).sw → D j ≤ 1/2 * (n j * n j)) :
    ∀ t, t + 1 ≤ J → (∑ j ∈ Finset.range (t+1), if Starts α j then n (j+1) ^ 2 / 2
        else (n j - n (j+1)) ^ 2 / 2) +
          (1 / mr α (t+1) - 1/2 - if (row α (t+1)).sw then 1/2 else 0) * n (t+1) ^ 2 ≤
      ∑ j ∈ Finset.range (t+1), (1 / mr α (j+1) * n (j+1) ^ 2 -
        (if 1 ≤ j then ((row α (j+1)).σ * (row α j).σ + 1) * P (j+1) else 0) -
        if (row α (j+1)).sw then D (j+1) else 0) := by
  intro t
  induction t with
  | zero =>
    intro h1
    have hs : Starts α 0 := Or.inl rfl
    rw [Finset.sum_range_one, Finset.sum_range_one, ite_eq_left hs,
      ite_eq_right (show ¬ (1 ≤ 0) by norm_num)]
    by_cases h2 : (row α (0+1)).sw
    · have := hD (0+1) (by norm_num) h1 h2
      rw [ite_eq_left h2, ite_eq_left h2]; nlinarith
    · rw [ite_eq_right h2, ite_eq_right h2]; nlinarith
  | succ t ih =>
    intro h1
    rw [Finset.sum_range_succ, Finset.sum_range_succ _ (t+1)]
    have i1 := ih (by omega)
    have hd : 0 < (row α (t+1)).d := h.d_pos (t+1) (by omega) (by omega)
    have hm : mr α (t+1) = 1 := ite_eq_right hd.ne'
    rw [hm] at i1
    have hσ := sg_sq α (t+1)
    have e : row α (t+1+1) = (row α (t+1)).next := rfl
    have hp := hP (t+1+1) (by omega) h1
    rw [Nat.add_sub_cancel] at hp
    have key : (if Starts α (t+1) then n (t+1+1) ^ 2 / 2 else (n (t+1) - n (t+1+1)) ^ 2 / 2) - n (t+1+1) ^ 2 / 2 ≤
        (1 / 1 - 1/2 - if (row α (t+1)).sw then 1/2 else 0) * n (t+1) ^ 2 -
          (if 1 ≤ t + 1 then ((row α (t+1+1)).σ * (row α (t+1)).σ + 1) * P (t+1+1) else 0) := by
      rw [ite_eq_left (show 1 ≤ t + 1 by omega)]
      by_cases hs : (row α (t+1)).sw
      · have hσ' : (row α (t+1+1)).σ = -(row α (t+1)).σ := by rw [e, Step.next_sw _ hs.2]
        rw [ite_eq_left (show Starts α (t+1) from Or.inr hs), ite_eq_left hs, hσ']
        have : (-(row α (t+1)).σ * (row α (t+1)).σ + 1) = 0 := by linarith
        rw [this]; norm_num
      · have hσ' : (row α (t+1+1)).σ = (row α (t+1)).σ := by
          rw [e, Step.next_not _ fun h3 => hs ⟨hd, h3⟩]
        have hS : ¬ Starts α (t+1) := by
          rintro (h3 | h3)
          · omega
          · exact hs h3
        rw [ite_eq_right hS, ite_eq_right hs, hσ', hσ]
        nlinarith
    have last : (1 / mr α (t+1+1) - 1/2 - if (row α (t+1+1)).sw then 1/2 else 0) * n (t+1+1) ^ 2 + n (t+1+1) ^ 2 / 2 ≤
        1 / mr α (t+1+1) * n (t+1+1) ^ 2 - if (row α (t+1+1)).sw then D (t+1+1) else 0 := by
      by_cases h2 : (row α (t+1+1)).sw
      · have := hD (t+1+1) (by omega) h1 h2
        rw [ite_eq_left h2, ite_eq_left h2]; nlinarith
      · rw [ite_eq_right h2, ite_eq_right h2]; nlinarith
    linarith

/-- (4.26): re ⟨Y, (B-𝒦)Y⟩ ≥ ½ Σ_runs (‖Y_r‖² + Σ (‖Y_i‖ - ‖Y_{i+1}‖)²). -/
theorem form_gap (h : Complete α J) (hY : ∀ j, MemLp (Y j) 2) : gapSum α J Y ≤ (formB α J Y).re := by
  have hL := h.isLen
  obtain ⟨t, rfl⟩ : ∃ t, J = t + 1 := ⟨J - 1, by have := h.one_le; omega⟩
  set P : ℕ → ℝ := fun j => cpair (sP (row α j).c) (Y j) (Y (j-1)) with hPdef
  set D : ℕ → ℝ := fun j => cpair (dP (row α j).c (row α j).d) (Y j) (Y j) with hDdef
  have hc : ∀ j, 1 ≤ j → j ≤ t + 1 → 0 < (row α j).c := fun j h1 h2 => hL.c_pos h1 (by exact_mod_cast h2)
  have g := gap_seq h (fun j => nrm (Y j)) P D
    (fun j h1 h2 => cpair_le (half_sP (hc j (by omega) h2)) (hY j) (hY (j-1)))
    (fun j h1 h2 h3 => cpair_le (half_dP (hc j h1 h2) h3.1) (hY j) (hY j)) t le_rfl
  have hd := h.d_last
  have hm : mr α (t+1) = 2 := ite_eq_left hd
  have hs : ¬ (row α (t+1)).sw := fun h3 => by rw [Step.sw, hd] at h3; exact lt_irrefl _ h3.1
  rw [hm, ite_eq_right hs] at g
  have e1 : gapSum α (t+1) Y = (∑ j ∈ Finset.range (t+1), if Starts α j then nrm (Y (j+1)) ^ 2 / 2
        else (nrm (Y j) - nrm (Y (j+1))) ^ 2 / 2) + (1 / 2 - 1/2 - 0) * nrm (Y (t+1)) ^ 2 := by
    unfold gapSum
    rw [Finset.mul_sum, sub_self, sub_zero, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  rw [e1]
  refine g.trans (le_of_eq ?_)
  -- the form, with the upper neighbours shifted to the lower ones
  have e2 : (formB α (t+1) Y).re = ∑ j ∈ Finset.range (t+1), (1 / mr α (j+1) * nrm (Y (j+1)) ^ 2 -
      ((if 2 ≤ j + 1 then (row α (j+1)).σ * (row α (j+1-1)).σ * P (j+1) else 0) +
      (if j + 1 < t + 1 then P (j+1+1) else 0) + (if (row α (j+1)).sw then D (j+1) else 0))) := by
    unfold formB
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j + 1 ≤ t + 1 := by have := Finset.mem_range.1 hj; omega
    rw [row_form hL hY (by omega) hj']
    have : ∀ (_ : j + 1 < t + 1), cpair (sP (row α (j+1+1)).c) (Y (j+1)) (Y (j+1+1)) = P (j+1+1) := fun h3 =>
      cpair_symm (half_sP (hc (j+1+1) (by omega) (by omega))) (hY _) (hY _)
    congr 3
    split_ifs with h3
    · exact this h3
    · rfl
  have e3 : ∑ j ∈ Finset.range (t+1), (if j + 1 < t + 1 then P (j+1+1) else 0) =
      ∑ j ∈ Finset.range (t+1), (if 1 ≤ j then P (j+1) else 0) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ', ite_eq_right (lt_irrefl _),
      ite_eq_right (by norm_num)]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  rw [e2]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, e3]
  have e4 : ∑ j ∈ Finset.range (t+1), (if 1 ≤ j then ((row α (j+1)).σ * (row α j).σ + 1) * P (j+1) else 0) =
      ∑ j ∈ Finset.range (t+1), (if 2 ≤ j + 1 then (row α (j+1)).σ * (row α (j+1-1)).σ * P (j+1) else 0) +
      ∑ j ∈ Finset.range (t+1), (if 1 ≤ j then P (j+1) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.add_sub_cancel]
    by_cases h3 : 1 ≤ j
    · rw [ite_eq_left h3, ite_eq_left (by omega), ite_eq_left h3]; ring
    · rw [ite_eq_right h3, ite_eq_right (by omega), ite_eq_right h3]; ring
  rw [e4]; ring

/-- On a fixed table the form dominates c₀ ‖Y‖², with c₀ = 1/(2J²). -/
theorem form_coercive (h : Complete α J) (hY : ∀ j, MemLp (Y j) 2) :
    1 / (2 * (J:ℝ) ^ 2) * ∑ j ∈ Finset.range J, nrm (Y (j+1)) ^ 2 ≤ (formB α J Y).re := by
  refine le_trans ?_ (form_gap h hY)
  have hJ : (0:ℝ) < J := by exact_mod_cast h.one_le
  set S : ℕ → ℝ := fun j => if Starts α j then nrm (Y (j+1)) ^ 2 else (nrm (Y j) - nrm (Y (j+1))) ^ 2 with hS
  have hS0 : ∀ j, 0 ≤ S j := fun j => by simp only [hS]; split_ifs <;> positivity
  have step : ∀ t, nrm (Y (t+1)) ≤ ∑ j ∈ Finset.range (t+1), √(S j) := by
    intro t
    induction t with
    | zero =>
      rw [Finset.sum_range_one]
      simp only [hS]
      rw [ite_eq_left (show Starts α 0 from Or.inl rfl), Real.sqrt_sq (nrm_nonneg _)]
    | succ t ih =>
      rw [Finset.sum_range_succ]
      by_cases h3 : Starts α (t+1)
      · have e : √(S (t+1)) = nrm (Y (t+1+1)) := by
          simp only [hS]; rw [ite_eq_left h3, Real.sqrt_sq (nrm_nonneg _)]
        rw [e]
        have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range (t+1)) => Real.sqrt_nonneg (S j)
        linarith
      · have e : √(S (t+1)) = |nrm (Y (t+1)) - nrm (Y (t+1+1))| := by
          simp only [hS]; rw [ite_eq_right h3, Real.sqrt_sq_eq_abs]
        rw [e]
        have := neg_abs_le (nrm (Y (t+1)) - nrm (Y (t+1+1)))
        linarith
  have bound : ∀ t ∈ Finset.range J, nrm (Y (t+1)) ^ 2 ≤ J * ∑ j ∈ Finset.range J, S j := by
    intro t ht
    have ht' := Finset.mem_range.1 ht
    have h1 : nrm (Y (t+1)) ≤ ∑ j ∈ Finset.range J, √(S j) := (step t).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => Real.sqrt_nonneg _)
    have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.range J) (f := fun j => √(S j))
    rw [Finset.card_range] at h2
    calc _ ≤ (∑ j ∈ Finset.range J, √(S j)) ^ 2 := pow_le_pow_left₀ (nrm_nonneg _) h1 2
      _ ≤ _ := h2
      _ = _ := by congr 1; exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hS0 j)
  have h3 := Finset.sum_le_sum bound
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
  have e : gapSum α J Y = 1/2 * ∑ j ∈ Finset.range J, S j := rfl
  rw [e]
  calc _ ≤ 1 / (2 * (J:ℝ) ^ 2) * (J * (J * ∑ j ∈ Finset.range J, S j)) := by gcongr
    _ = _ := by field_simp

end Form

/-! ### The derivative of the terminal h in the field, (4.23) -/

/-- ∂_z h_{J_*}|_l = (s/2)(θ̄₊ + θ̄₋ - 1). -/
theorem hasDerivAt_hP_z {α : ℝ} {j : ℕ} (hd : (row α j).d = 0) (z t : ℝ) :
    HasDerivAt (fun z => hP α z j t)
      ((((row α j).u + (row α j).v : ℕ) : ℝ) / 2 * (thp α z j t + thm α z j t - 1)) z := by
  set s : ℝ := (((row α j).u + (row α j).v : ℕ) : ℝ) with hs
  have e : (fun z => hP α z j t) = fun z => Real.log (1 + 2 * Real.cosh (s * z / 2) * Real.exp t +
      Real.exp (2*t)) := funext fun z => ite_eq_left hd
  have hg : HasDerivAt (fun z : ℝ => s * z / 2) (s / 2) z := by
    simpa using ((hasDerivAt_id z).const_mul s).div_const 2
  have hpos : 0 < 1 + 2 * Real.cosh (s * z / 2) * Real.exp t + Real.exp (2*t) := by
    have := Real.cosh_pos (s * z / 2); positivity
  have h1 : HasDerivAt (fun z => 1 + 2 * Real.cosh (s * z / 2) * Real.exp t + Real.exp (2*t))
      (2 * (Real.sinh (s * z / 2) * (s / 2)) * Real.exp t) z :=
    (((hg.cosh.const_mul 2).mul_const (Real.exp t)).const_add 1).add_const _
  rw [e]
  refine (h1.log hpos.ne').congr_deriv ?_
  have hp : thp α z j t = (1 + Real.exp (t - s * z / 2))⁻¹ := rfl
  have hq : thm α z j t = (1 + Real.exp (-t - s * z / 2))⁻¹ := rfl
  rw [hp, hq]
  generalize s * z / 2 = γ at *
  have p1 := Real.exp_pos t
  have p2 := Real.exp_pos γ
  have e1 : Real.exp (t - γ) = Real.exp t / Real.exp γ := Real.exp_sub _ _
  have e2 : Real.exp (-t - γ) = 1 / (Real.exp t * Real.exp γ) := by
    rw [show -t - γ = -(t+γ) by ring, Real.exp_neg, Real.exp_add, one_div]
  have e3 : Real.exp (2*t) = Real.exp t ^ 2 := by rw [two_mul, Real.exp_add, sq]
  rw [Real.sinh_eq, Real.cosh_eq, Real.exp_neg, e1, e2, e3] at *
  generalize Real.exp t = X at *
  generalize Real.exp γ = Γ at *
  have n1 : 1 + X / Γ ≠ 0 := by positivity
  have n2 : 1 + 1 / (X * Γ) ≠ 0 := by positivity
  have n3 : 1 + 2 * ((Γ + Γ⁻¹) / 2) * X + X ^ 2 ≠ 0 := by positivity
  have n4 : Γ + X ≠ 0 := by positivity
  have n5 : X * Γ + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- 0 < q_j < m_j. -/
theorem qP_mem (α z : ℝ) (j : ℕ) (t : ℝ) : 0 < qP α z j t ∧ qP α z j t < mr α j := by
  unfold qP mr
  by_cases hd : (row α j).d = 0
  · rw [ite_eq_left hd, ite_eq_left hd]
    have h1 : 0 < thp α z j t ∧ thp α z j t < 1 := by
      have := Real.exp_pos (t - (row α j).gam z)
      exact ⟨by unfold thp; positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩
    have h2 : 0 < thm α z j t ∧ thm α z j t < 1 := by
      have := Real.exp_pos (-t - (row α j).gam z)
      exact ⟨by unfold thm; positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · rw [ite_eq_right hd, ite_eq_right hd]
    have := Real.exp_pos t
    exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

#print axioms form_gap
#print axioms form_coercive
#print axioms hasDerivAt_hP_z
#print axioms nrm_eq

end XXZ.AnnalsGibbs.TBA.Plane
end
