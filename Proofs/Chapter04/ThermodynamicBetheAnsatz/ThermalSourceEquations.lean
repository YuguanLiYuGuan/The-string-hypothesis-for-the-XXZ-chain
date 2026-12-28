import AnnalsGibbs.ClaudeTBAAxSrc
import AnnalsGibbs.ClaudeTBAAxKer
import AnnalsGibbs.ClaudeTBARaw

/-!
The scalar factors of Section 4.2 for Δ ≥ 1 and the first line of (4.13) (07_thermal.tex).  A pair of dimension d and centre ζ
gives two sites with the arguments r_± = ζ - y ± (η + λ/2).  It contributes the factors Q*_{d-1}(r) to 𝒯_1(y), (3.20), and for
d > D the factors Q*_{d-D}(r) are removed from 𝒯_D(y) in (3.22).  With D = j + 1 and d = k + 1 the factors removed in

  e^{h_j(x)} = 𝒯_D(x+η) 𝒯_D(x-η)/(𝒯_1(x+Dη) 𝒯_1(x-Dη)),  e^{l_j(x)} = 𝒯_{D-1}(x) 𝒯_{D+1}(x)/(𝒯_1(x+Dη) 𝒯_1(x-Dη))

are quotients of explicit products of φ.  After the cancellation of common factors they have no zeros and poles for real x and
small λ.  The derivatives of their logarithms at λ = 0 are computed on the line, φ(u) = u/2 and η = i, and on the circle,
φ(u) = sin(u/2) and η = it.  The last part contains the temperature pairs, d = 2 and ζ = 0, and the masses of the kernels C_{jk}.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Column
open Raw

variable {ϕ : ℂ → ℂ} {η : ℂ}

/-! ### The products Q* -/

/-- Q*_l(u) = ∏_{j=1}^l φ(u + (l+1-2j)η), with Q*_0 = 1. -/
def Qs (ϕ : ℂ → ℂ) (η : ℂ) (l : ℕ) (u : ℂ) : ℂ := ∏ i ∈ range l, ϕ (u + ((l:ℂ) - 1 - 2 * (i:ℂ)) * η)

theorem Qs_zero (u : ℂ) : Qs ϕ η 0 u = 1 := by simp [Qs]
theorem Qs_one (u : ℂ) : Qs ϕ η 1 u = ϕ u := by simp [Qs]

theorem Qs_add (m n : ℕ) (u : ℂ) : Qs ϕ η (m+n) u = Qs ϕ η m (u + n * η) * Qs ϕ η n (u - m * η) := by
  unfold Qs
  rw [Finset.prod_range_add]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ => ?_ <;> congr 1 <;> push_cast <;> ring

/-- Cancellation on one leg in e^{h_j}, D = j + 1 and d = k + 1. -/
theorem leg_R (j k : ℕ) (r : ℂ) : Qs ϕ η (k-j) (r + η) * Qs ϕ η (k-j) (r - η) *
    (Qs ϕ η (min j k) (r + (max j k + 1 : ℕ) * η) * Qs ϕ η (min j k) (r - (max j k + 1 : ℕ) * η)) =
      Qs ϕ η k (r + (j + 1 : ℕ) * η) * Qs ϕ η k (r - (j + 1 : ℕ) * η) := by
  rcases le_total k j with h | h
  · rw [Nat.sub_eq_zero_of_le h, min_eq_right h, max_eq_left h, Qs_zero, Qs_zero]; ring
  · obtain ⟨m, rfl⟩ : ∃ m, k = j + m := ⟨k - j, by omega⟩
    rw [show j + m - j = m by omega, min_eq_left h, max_eq_right h, Qs_add j m (r + (j + 1 : ℕ) * η),
      add_comm j m, Qs_add m j (r - (j + 1 : ℕ) * η)]
    have e1 : r + (j + 1 : ℕ) * η + (m:ℂ) * η = r + (m + j + 1 : ℕ) * η := by push_cast; ring
    have e2 : r + (j + 1 : ℕ) * η - (j:ℂ) * η = r + η := by push_cast; ring
    have e3 : r - (j + 1 : ℕ) * η + (j:ℂ) * η = r - η := by push_cast; ring
    have e4 : r - (j + 1 : ℕ) * η - (m:ℂ) * η = r - (m + j + 1 : ℕ) * η := by push_cast; ring
    rw [e1, e2, e3, e4]
    ring

/-- Cancellation on one leg in e^{l_j}: one factor more, φ(r), at j = k only. -/
theorem leg_B (j k : ℕ) (r : ℂ) : Qs ϕ η (k + 1 - j) r * Qs ϕ η (k + 1 - (j + 2)) r *
    (Qs ϕ η (min j k) (r + (max j k + 1 : ℕ) * η) * Qs ϕ η (min j k) (r - (max j k + 1 : ℕ) * η)) =
      Qs ϕ η k (r + (j + 1 : ℕ) * η) * Qs ϕ η k (r - (j + 1 : ℕ) * η) * if j = k then ϕ r else 1 := by
  rw [← leg_R j k r]
  rcases lt_trichotomy k j with h | rfl | h
  · rw [show k + 1 - j = 0 by omega, show k + 1 - (j+2) = 0 by omega, show k - j = 0 by omega, ite_eq_right (by omega)]
    simp only [Qs_zero]; ring
  · rw [show k + 1 - k = 1 by omega, show k + 1 - (k+2) = 0 by omega, Nat.sub_self, ite_eq_left rfl]
    simp only [Qs_zero, Qs_one]; ring
  · obtain ⟨m, rfl⟩ : ∃ m, k = j + (m + 1) := ⟨k - j - 1, by omega⟩
    rw [show j + (m+1) + 1 - j = (m+1) + 1 by omega, show j + (m+1) + 1 - (j+2) = m by omega,
      show j + (m+1) - j = m + 1 by omega, ite_eq_right (by omega), Qs_add (m+1) 1 r, Qs_add m 1 (r - η)]
    have e1 : r + ((1:ℕ):ℂ) * η = r + η := by push_cast; ring
    have e2 : r - η + ((1:ℕ):ℂ) * η = r := by push_cast; ring
    have e3 : r - η - (m:ℂ) * η = r - ((m+1:ℕ):ℂ) * η := by push_cast; ring
    rw [e1, e2, e3]
    ring

/-! ### The factors of a pair -/

/-- The product over the two sites of a pair, with the arguments r_± = w ± (η + λ/2), w = ζ - y. -/
def two (η : ℂ) (f : ℂ → ℂ) (w lam : ℂ) : ℂ := f (w + (η + lam/2)) * f (w - (η + lam/2))

/-- The factors Q*_{d-D}(r) of the two sites of a pair of dimension d that are removed from 𝒯_D(y) in (3.22), w = ζ - y.  They are
equal to 1 for d ≤ D.  For D = 1 they are the factor of the pair in 𝒯_1(y), (3.20). -/
def rem (ϕ : ℂ → ℂ) (η : ℂ) (d D : ℕ) (w lam : ℂ) : ℂ := two η (Qs ϕ η (d - D)) w lam

/-- The factors of a pair of dimension d = k + 1 that are removed in e^{h_j(x)} = 𝒯_D(x+η) 𝒯_D(x-η)/(𝒯_1(x+Dη) 𝒯_1(x-Dη)),
D = j + 1, with w = ζ - x. -/
def quotR (ϕ : ℂ → ℂ) (η : ℂ) (j k : ℕ) (w lam : ℂ) : ℂ :=
  rem ϕ η (k+1) (j+1) (w - η) lam * rem ϕ η (k+1) (j+1) (w + η) lam /
    (rem ϕ η (k+1) 1 (w - (j+1:ℕ) * η) lam * rem ϕ η (k+1) 1 (w + (j+1:ℕ) * η) lam)

/-- The same for e^{l_j(x)} = 𝒯_{D-1}(x) 𝒯_{D+1}(x)/(𝒯_1(x+Dη) 𝒯_1(x-Dη)). -/
def quotB (ϕ : ℂ → ℂ) (η : ℂ) (j k : ℕ) (w lam : ℂ) : ℂ :=
  rem ϕ η (k+1) j w lam * rem ϕ η (k+1) (j+2) w lam /
    (rem ϕ η (k+1) 1 (w - (j+1:ℕ) * η) lam * rem ϕ η (k+1) 1 (w + (j+1:ℕ) * η) lam)

/-- The denominators that remain after the cancellation. -/
def den (ϕ : ℂ → ℂ) (η : ℂ) (j k : ℕ) (w lam : ℂ) : ℂ :=
  two η (fun r => Qs ϕ η (min j k) (r + (max j k + 1 : ℕ) * η) * Qs ϕ η (min j k) (r - (max j k + 1 : ℕ) * η)) w lam

/-- The numerators that remain in e^{l_j}: φ(r_+) φ(r_-) for j = k, and 1 for j ≠ k. -/
def num (ϕ : ℂ → ℂ) (η : ℂ) (j k : ℕ) (w lam : ℂ) : ℂ := two η (fun r => if j = k then ϕ r else 1) w lam

/-- The removed factors of e^{h_j} after the cancellation. -/
def facR (ϕ : ℂ → ℂ) (η : ℂ) (j k : ℕ) (w lam : ℂ) : ℂ := (den ϕ η j k w lam)⁻¹

/-- The removed factors of e^{l_j} after the cancellation. -/
def facB (ϕ : ℂ → ℂ) (η : ℂ) (j k : ℕ) (w lam : ℂ) : ℂ := num ϕ η j k w lam * (den ϕ η j k w lam)⁻¹

theorem cancel_R (j k : ℕ) (w lam : ℂ) :
    rem ϕ η (k+1) (j+1) (w - η) lam * rem ϕ η (k+1) (j+1) (w + η) lam * den ϕ η j k w lam =
      rem ϕ η (k+1) 1 (w - (j+1:ℕ) * η) lam * rem ϕ η (k+1) 1 (w + (j+1:ℕ) * η) lam := by
  have h1 := leg_R (ϕ := ϕ) (η := η) j k (w + (η + lam/2))
  have h2 := leg_R (ϕ := ϕ) (η := η) j k (w - (η + lam/2))
  unfold rem den two
  rw [show k + 1 - (j + 1) = k - j by omega, show k + 1 - 1 = k by omega,
    show w - η + (η + lam/2) = w + (η + lam/2) - η by ring, show w - η - (η + lam/2) = w - (η + lam/2) - η by ring,
    show w + η + (η + lam/2) = w + (η + lam/2) + η by ring, show w + η - (η + lam/2) = w - (η + lam/2) + η by ring,
    show w - (j+1:ℕ) * η + (η + lam/2) = w + (η + lam/2) - (j+1:ℕ) * η by ring,
    show w - (j+1:ℕ) * η - (η + lam/2) = w - (η + lam/2) - (j+1:ℕ) * η by ring,
    show w + (j+1:ℕ) * η + (η + lam/2) = w + (η + lam/2) + (j+1:ℕ) * η by ring,
    show w + (j+1:ℕ) * η - (η + lam/2) = w - (η + lam/2) + (j+1:ℕ) * η by ring]
  have h3 := congrArg₂ (· * ·) h1 h2
  linear_combination h3

theorem cancel_B (j k : ℕ) (w lam : ℂ) :
    rem ϕ η (k+1) j w lam * rem ϕ η (k+1) (j+2) w lam * den ϕ η j k w lam =
      rem ϕ η (k+1) 1 (w - (j+1:ℕ) * η) lam * rem ϕ η (k+1) 1 (w + (j+1:ℕ) * η) lam * num ϕ η j k w lam := by
  have h1 := leg_B (ϕ := ϕ) (η := η) j k (w + (η + lam/2))
  have h2 := leg_B (ϕ := ϕ) (η := η) j k (w - (η + lam/2))
  unfold rem den num two
  rw [show k + 1 - 1 = k by omega,
    show w - (j+1:ℕ) * η + (η + lam/2) = w + (η + lam/2) - (j+1:ℕ) * η by ring,
    show w - (j+1:ℕ) * η - (η + lam/2) = w - (η + lam/2) - (j+1:ℕ) * η by ring,
    show w + (j+1:ℕ) * η + (η + lam/2) = w + (η + lam/2) + (j+1:ℕ) * η by ring,
    show w + (j+1:ℕ) * η - (η + lam/2) = w - (η + lam/2) + (j+1:ℕ) * η by ring]
  have h3 := congrArg₂ (· * ·) h1 h2
  linear_combination h3

/-- Wherever the factor of the pair in 𝒯_1(x+Dη) 𝒯_1(x-Dη) does not vanish, the removed factors are the cancelled ones. -/
theorem quotR_eq {j k : ℕ} {w lam : ℂ}
    (h : rem ϕ η (k+1) 1 (w - (j+1:ℕ) * η) lam * rem ϕ η (k+1) 1 (w + (j+1:ℕ) * η) lam ≠ 0) :
    quotR ϕ η j k w lam = facR ϕ η j k w lam := by
  have h1 := cancel_R (ϕ := ϕ) (η := η) j k w lam
  have h2 : den ϕ η j k w lam ≠ 0 := fun h3 => h (by rw [← h1, h3, mul_zero])
  unfold quotR facR
  rw [← h1] at h ⊢
  rw [div_eq_iff h, inv_mul_eq_div, mul_div_assoc, div_self h2, mul_one]

theorem quotB_eq {j k : ℕ} {w lam : ℂ}
    (h : rem ϕ η (k+1) 1 (w - (j+1:ℕ) * η) lam * rem ϕ η (k+1) 1 (w + (j+1:ℕ) * η) lam ≠ 0) :
    quotB ϕ η j k w lam = facB ϕ η j k w lam := by
  have h1 := cancel_R (ϕ := ϕ) (η := η) j k w lam
  have h2 : den ϕ η j k w lam ≠ 0 := fun h3 => h (by rw [← h1, h3, mul_zero])
  have h3 := cancel_B (ϕ := ϕ) (η := η) j k w lam
  unfold quotB facB
  rw [div_eq_iff h]
  field_simp
  linear_combination h3

/-! ### Shifts by integers -/

/-- The factors of Q*_m(w + μ + nη), with their integer shifts. -/
def chain (ϕ : ℂ → ℂ) (η : ℂ) (m : ℕ) (n : ℤ) (w μ : ℂ) : ℂ :=
  ∏ i ∈ range m, ϕ (w + μ + ((n + m - 1 - 2 * i : ℤ) : ℂ) * η)

theorem Qs_chain (m : ℕ) (n : ℤ) (w μ : ℂ) {u : ℂ} (hu : u = w + μ + n * η) : Qs ϕ η m u = chain ϕ η m n w μ := by
  subst hu
  unfold Qs chain
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  push_cast; ring

theorem den_chain (j k : ℕ) (w lam : ℂ) : den ϕ η j k w lam =
    chain ϕ η (min j k) (1 + (max j k + 1 : ℕ)) w (lam/2) * chain ϕ η (min j k) (1 - (max j k + 1 : ℕ)) w (lam/2) *
      (chain ϕ η (min j k) (-1 + (max j k + 1 : ℕ)) w (-(lam/2)) *
        chain ϕ η (min j k) (-1 - (max j k + 1 : ℕ)) w (-(lam/2))) := by
  unfold den two
  beta_reduce
  generalize max j k + 1 = p
  rw [Qs_chain (min j k) (1 + (p:ℤ)) w (lam/2) (by push_cast; ring),
    Qs_chain (min j k) (1 - (p:ℤ)) w (lam/2) (by push_cast; ring),
    Qs_chain (min j k) (-1 + (p:ℤ)) w (-(lam/2)) (by push_cast; ring),
    Qs_chain (min j k) (-1 - (p:ℤ)) w (-(lam/2)) (by push_cast; ring)]

theorem num_chain (j k : ℕ) (w lam : ℂ) : num ϕ η j k w lam =
    if j = k then chain ϕ η 1 1 w (lam/2) * chain ϕ η 1 (-1) w (-(lam/2)) else 1 := by
  unfold num two
  split_ifs with h
  · beta_reduce
    rw [← Qs_one (ϕ := ϕ) (η := η) (w + (η + lam/2)), ← Qs_one (ϕ := ϕ) (η := η) (w - (η + lam/2)),
      Qs_chain 1 1 w (lam/2) (by push_cast; ring), Qs_chain 1 (-1) w (-(lam/2)) (by push_cast; ring)]
  · rw [one_mul]

theorem chain_ne {t : ℝ} (hz : ∀ u : ℂ, u.im ≠ 0 → ϕ u ≠ 0) {m : ℕ} {n : ℤ}
    (hn : ∀ i : ℕ, i < m → n + m - 1 - 2 * i ≠ 0) (x : ℝ) {μ : ℂ} (hμ : |μ.im| < t) :
    chain ϕ (t * Complex.I) m n x μ ≠ 0 := by
  have ht : 0 < t := (abs_nonneg _).trans_lt hμ
  refine Finset.prod_ne_zero_iff.2 fun i hi => hz _ fun h => ?_
  have h1 := hn i (Finset.mem_range.1 hi)
  generalize n + m - 1 - 2 * (i:ℤ) = q at h h1
  have h2 : μ.im + q * t = 0 := by simpa using h
  have h3 : (1:ℝ) ≤ |(q:ℝ)| := by exact_mod_cast Int.one_le_abs h1
  have h4 : |μ.im| = |(q:ℝ)| * t := by
    rw [show μ.im = -(q * t) by linarith, abs_neg, abs_mul, abs_of_pos ht]
  nlinarith

/-- The remaining shifts of the denominators are not zero: they have size at least t for real w and λ = 0. -/
theorem den_ne {t : ℝ} (hz : ∀ u : ℂ, u.im ≠ 0 → ϕ u ≠ 0) (j k : ℕ) (x : ℝ) {lam : ℂ} (hl : |lam.im| < 2 * t) :
    den ϕ (t * Complex.I) j k x lam ≠ 0 := by
  have h1 : |(lam/2).im| < t := by
    rw [show (lam/2).im = lam.im / 2 by simp, abs_div, abs_two]; linarith
  have h2 : |(-(lam/2)).im| < t := by rwa [Complex.neg_im, abs_neg]
  rw [den_chain]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) (mul_ne_zero ?_ ?_) <;>
    first
    | exact chain_ne hz (fun i hi => by push_cast; omega) x h1
    | exact chain_ne hz (fun i hi => by push_cast; omega) x h2

theorem num_ne {t : ℝ} (hz : ∀ u : ℂ, u.im ≠ 0 → ϕ u ≠ 0) (j k : ℕ) (x : ℝ) {lam : ℂ} (hl : |lam.im| < 2 * t) :
    num ϕ (t * Complex.I) j k x lam ≠ 0 := by
  have h1 : |(lam/2).im| < t := by
    rw [show (lam/2).im = lam.im / 2 by simp, abs_div, abs_two]; linarith
  have h2 : |(-(lam/2)).im| < t := by rwa [Complex.neg_im, abs_neg]
  rw [num_chain]
  split_ifs
  · exact mul_ne_zero (chain_ne hz (fun i hi => by push_cast; omega) x h1)
      (chain_ne hz (fun i hi => by push_cast; omega) x h2)
  · exact one_ne_zero

/-! ### Logarithmic derivatives -/

theorem chain_diff (hd : Differentiable ℂ ϕ) (m : ℕ) (n : ℤ) (w c : ℂ) :
    Differentiable ℂ fun lam => chain ϕ η m n w (c * lam) := by
  unfold chain
  exact Differentiable.fun_finsetProd fun i _ => hd.comp (by fun_prop)

/-- The derivative of log Q*_m in the displacement: a sum over the factors. -/
theorem logDeriv_chain (hd : Differentiable ℂ ϕ) {m : ℕ} {n : ℤ} {w : ℂ} (c : ℂ) (hn : chain ϕ η m n w 0 ≠ 0) :
    logDeriv (fun lam => chain ϕ η m n w (c * lam)) 0 =
      c * ∑ i ∈ range m, logDeriv ϕ (w + ((n + m - 1 - 2 * i : ℤ) : ℂ) * η) := by
  unfold chain at hn ⊢
  have hn' := Finset.prod_ne_zero_iff.1 hn
  have h0 := logDeriv_fun_prod (s := range m) (x := (0:ℂ))
    (f := fun (i : ℕ) lam => ϕ (w + c * lam + ((n + m - 1 - 2 * i : ℤ) : ℂ) * η))
    (fun i hi => by simpa using hn' i hi) (fun i _ => (hd _).comp (0:ℂ) (by fun_prop))
  rw [h0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : HasDerivAt (fun lam => w + c * lam + ((n + m - 1 - 2 * i : ℤ) : ℂ) * η) c 0 := by
    simpa using (((hasDerivAt_id (0:ℂ)).const_mul c).const_add w).add_const (((n + m - 1 - 2 * i : ℤ) : ℂ) * η)
  have h1 := logDeriv_comp (f := ϕ) (g := fun lam => w + c * lam + ((n + m - 1 - 2 * i : ℤ) : ℂ) * η) (x := 0)
    (hd _) h2.differentiableAt
  rw [h2.deriv] at h1
  rw [mul_comm c]
  refine h1.trans ?_
  rw [mul_zero, add_zero]

theorem logDeriv_four {a b c d : ℂ → ℂ} (ha : Differentiable ℂ a) (hb : Differentiable ℂ b) (hc : Differentiable ℂ c)
    (hd : Differentiable ℂ d) (h : a 0 * b 0 * (c 0 * d 0) ≠ 0) :
    logDeriv (fun l => a l * b l * (c l * d l)) 0 = logDeriv a 0 + logDeriv b 0 + (logDeriv c 0 + logDeriv d 0) := by
  have h12 := left_ne_zero_of_mul h
  have h34 := right_ne_zero_of_mul h
  have e1 := logDeriv_fun_mul (f := fun l => a l * b l) (g := fun l => c l * d l) 0 h12 h34 (ha.mul hb).differentiableAt
    (hc.mul hd).differentiableAt
  have e2 := logDeriv_fun_mul (f := a) (g := b) 0 (left_ne_zero_of_mul h12) (right_ne_zero_of_mul h12) ha.differentiableAt
    hb.differentiableAt
  have e3 := logDeriv_fun_mul (f := c) (g := d) 0 (left_ne_zero_of_mul h34) (right_ne_zero_of_mul h34) hc.differentiableAt
    hd.differentiableAt
  rw [e1, e2, e3]

/-- The sums over the two legs telescope: with L_n = φ'/φ(w + nη), p = max(j,k) + 1 and m = min(j,k), the derivative of the
logarithm of the denominators at λ = 0 is ((L_{p+m} - L_{-p-m}) - (L_{p-m} - L_{m-p}))/2. -/
theorem logDeriv_den (hd : Differentiable ℂ ϕ) {j k : ℕ} {w : ℂ} (hn : den ϕ η j k w 0 ≠ 0) :
    logDeriv (den ϕ η j k w) 0 = 1/2 *
      ((logDeriv ϕ (w + ((j + k + 1 : ℕ) : ℂ) * η) - logDeriv ϕ (w - ((j + k + 1 : ℕ) : ℂ) * η)) -
        (logDeriv ϕ (w + ((max j k - min j k + 1 : ℕ) : ℂ) * η) -
          logDeriv ϕ (w - ((max j k - min j k + 1 : ℕ) : ℂ) * η))) := by
  have e : den ϕ η j k w = fun lam =>
      (chain ϕ η (min j k) (1 + (max j k + 1 : ℕ)) w (1/2 * lam) * chain ϕ η (min j k) (1 - (max j k + 1 : ℕ)) w (1/2 * lam)) *
        (chain ϕ η (min j k) (-1 + (max j k + 1 : ℕ)) w (-(1/2) * lam) *
          chain ϕ η (min j k) (-1 - (max j k + 1 : ℕ)) w (-(1/2) * lam)) := by
    funext lam
    rw [den_chain, show lam/2 = 1/2 * lam by ring, show -(1/2 * lam) = -(1/2) * lam by ring]
  rw [den_chain] at hn
  simp only [zero_div, neg_zero] at hn
  have h12 := left_ne_zero_of_mul hn
  have h34 := right_ne_zero_of_mul hn
  have d := chain_diff (η := η) hd (min j k)
  rw [e, logDeriv_four (d _ w _) (d _ w _) (d _ w _) (d _ w _) (by simpa using hn),
    logDeriv_chain hd _ (left_ne_zero_of_mul h12), logDeriv_chain hd _ (right_ne_zero_of_mul h12),
    logDeriv_chain hd _ (left_ne_zero_of_mul h34), logDeriv_chain hd _ (right_ne_zero_of_mul h34)]
  obtain ⟨L, hL⟩ : ∃ L : ℤ → ℂ, ∀ n : ℤ, logDeriv ϕ (w + (n:ℂ) * η) = L n := ⟨fun n => logDeriv ϕ (w + (n:ℂ) * η), fun _ => rfl⟩
  have hL1 : ∀ n : ℕ, logDeriv ϕ (w + (n:ℂ) * η) = L n := fun n => by rw [← hL]; push_cast; rfl
  have hL2 : ∀ n : ℕ, logDeriv ϕ (w - (n:ℂ) * η) = L (-n) := fun n => by rw [← hL]; congr 1; push_cast; ring
  rw [hL1, hL1, hL2, hL2]
  simp only [hL]
  have t1 := Finset.sum_range_sub' (fun i : ℕ => L ((max j k + 1 : ℕ) + (min j k : ℕ) - 2 * (i:ℤ))) (min j k)
  have t2 := Finset.sum_range_sub' (fun i : ℕ => L (-(max j k + 1 : ℕ) + (min j k : ℕ) - 2 * (i:ℤ))) (min j k)
  rw [Finset.sum_sub_distrib] at t1 t2
  rw [show ((max j k + 1 : ℕ):ℤ) + (min j k : ℕ) - 2 * ((0:ℕ):ℤ) = ((j + k + 1 : ℕ) : ℤ) by omega,
    show ((max j k + 1 : ℕ):ℤ) + (min j k : ℕ) - 2 * ((min j k : ℕ):ℤ) = ((max j k - min j k + 1 : ℕ) : ℤ) by omega] at t1
  rw [show -((max j k + 1 : ℕ):ℤ) + (min j k : ℕ) - 2 * ((0:ℕ):ℤ) = -((max j k - min j k + 1 : ℕ) : ℤ) by omega,
    show -((max j k + 1 : ℕ):ℤ) + (min j k : ℕ) - 2 * ((min j k : ℕ):ℤ) = -((j + k + 1 : ℕ) : ℤ) by omega] at t2
  have s1 : ∀ i : ℕ, (1 + ((max j k + 1 : ℕ):ℤ) + (min j k : ℕ) - 1 - 2 * i) = (max j k + 1 : ℕ) + (min j k : ℕ) - 2 * (i:ℤ) :=
    fun i => by ring
  have s2 : ∀ i : ℕ, (1 - ((max j k + 1 : ℕ):ℤ) + (min j k : ℕ) - 1 - 2 * i) = -(max j k + 1 : ℕ) + (min j k : ℕ) - 2 * (i:ℤ) :=
    fun i => by ring
  have s3 : ∀ i : ℕ, (-1 + ((max j k + 1 : ℕ):ℤ) + (min j k : ℕ) - 1 - 2 * i) =
      (max j k + 1 : ℕ) + (min j k : ℕ) - 2 * ((i+1 : ℕ):ℤ) := fun i => by push_cast; ring
  have s4 : ∀ i : ℕ, (-1 - ((max j k + 1 : ℕ):ℤ) + (min j k : ℕ) - 1 - 2 * i) =
      -(max j k + 1 : ℕ) + (min j k : ℕ) - 2 * ((i+1 : ℕ):ℤ) := fun i => by push_cast; ring
  simp only [s1, s2, s3, s4]
  linear_combination (1/2) * t1 + (1/2) * t2

/-- L_n - L_{-n} = -2πi a_n for n ≥ 1 and real x, where L_n(x) = φ'(x + nη)/φ(x + nη), η = it. -/
theorem L_sub (hd : Differentiable ℂ ϕ) (hz : ∀ u : ℂ, u.im ≠ 0 → ϕ u ≠ 0) {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    logDeriv ϕ (x + (n:ℂ) * (t * Complex.I)) - logDeriv ϕ (x - (n:ℂ) * (t * Complex.I)) =
      -(2 * π * Complex.I) * rawA ϕ t n 0 x := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : ϕ (x + (n:ℂ) * (t * Complex.I)) ≠ 0 := hz _ (by simp; exact ⟨by omega, ht.ne'⟩)
  have h2 : ϕ (x - (n:ℂ) * (t * Complex.I)) ≠ 0 := hz _ (by simp; exact ⟨by omega, ht.ne'⟩)
  have g1 : HasDerivAt (fun z : ℂ => z + (n:ℂ) * (t * Complex.I)) 1 (x:ℂ) := (hasDerivAt_id _).add_const _
  have g2 : HasDerivAt (fun z : ℂ => z - (n:ℂ) * (t * Complex.I)) 1 (x:ℂ) := (hasDerivAt_id _).sub_const _
  have e1 := logDeriv_comp (f := ϕ) (g := fun z : ℂ => z + (n:ℂ) * (t * Complex.I)) (x := (x:ℂ)) (hd _) g1.differentiableAt
  have e2 := logDeriv_comp (f := ϕ) (g := fun z : ℂ => z - (n:ℂ) * (t * Complex.I)) (x := (x:ℂ)) (hd _) g2.differentiableAt
  rw [g1.deriv, mul_one] at e1
  rw [g2.deriv, mul_one] at e2
  have e3 := logDeriv_div (f := ϕ ∘ fun z : ℂ => z + (n:ℂ) * (t * Complex.I)) (g := ϕ ∘ fun z : ℂ => z - (n:ℂ) * (t * Complex.I))
    (x:ℂ) h1 h2 ((hd _).comp _ g1.differentiableAt) ((hd _).comp _ g2.differentiableAt)
  rw [e1, e2] at e3
  have e4 : rawA ϕ t n 0 x = -(1 / (2 * π * Complex.I)) *
      logDeriv ((ϕ ∘ fun z : ℂ => z + (n:ℂ) * (t * Complex.I)) / (ϕ ∘ fun z : ℂ => z - (n:ℂ) * (t * Complex.I))) x := by
    unfold rawA
    congr 2
    funext z
    simp
  rw [e4, e3]
  have := Scat.two_pi_I_ne
  field_simp

/-! ### The logarithms of the removed factors -/

/-- The contribution of a pair to R_j: the logarithm of the removed factors of e^{h_j}, minus its value at λ = 0. -/
def Rj (ϕ : ℂ → ℂ) (η : ℂ) (j k : ℕ) (w lam : ℂ) : ℂ := Complex.log (facR ϕ η j k w lam / facR ϕ η j k w 0)

/-- The contribution of a pair to B_j: the logarithm of the removed factors of e^{l_j}, minus its value at λ = 0. -/
def Bj (ϕ : ℂ → ℂ) (η : ℂ) (j k : ℕ) (w lam : ℂ) : ℂ := Complex.log (facB ϕ η j k w lam / facB ϕ η j k w 0)

/-- Where the factors of the pair in 𝒯_1(x+Dη) 𝒯_1(x-Dη) do not vanish, no cancellation is needed. -/
theorem Rj_eq_quot {j k : ℕ} {w lam : ℂ}
    (h : rem ϕ η (k+1) 1 (w - (j+1:ℕ) * η) lam * rem ϕ η (k+1) 1 (w + (j+1:ℕ) * η) lam ≠ 0)
    (h0 : rem ϕ η (k+1) 1 (w - (j+1:ℕ) * η) 0 * rem ϕ η (k+1) 1 (w + (j+1:ℕ) * η) 0 ≠ 0) :
    Rj ϕ η j k w lam = Complex.log (quotR ϕ η j k w lam / quotR ϕ η j k w 0) ∧
      Bj ϕ η j k w lam = Complex.log (quotB ϕ η j k w lam / quotB ϕ η j k w 0) := by
  rw [quotR_eq h, quotR_eq h0, quotB_eq h, quotB_eq h0]
  exact ⟨rfl, rfl⟩

theorem hasDerivAt_logq {F : ℂ → ℂ} (hF : DifferentiableAt ℂ F 0) (h0 : F 0 ≠ 0) :
    HasDerivAt (fun lam => Complex.log (F lam / F 0)) (logDeriv F 0) 0 := by
  have h1 := (hF.hasDerivAt.div_const (F 0)).clog (by rw [div_self h0]; exact Complex.one_mem_slitPlane)
  rw [div_self h0, div_one] at h1
  exact h1

theorem den_diff (hd : Differentiable ℂ ϕ) (j k : ℕ) (w : ℂ) : Differentiable ℂ (den ϕ η j k w) := by
  unfold den two Qs
  fun_prop

theorem num_diff (hd : Differentiable ℂ ϕ) (j k : ℕ) (w : ℂ) : Differentiable ℂ (num ϕ η j k w) := by
  unfold num two
  split_ifs <;> fun_prop

theorem logDeriv_fun_inv {F : ℂ → ℂ} (hF : DifferentiableAt ℂ F 0) : logDeriv (fun lam => (F lam)⁻¹) 0 = -logDeriv F 0 := by
  have h := logDeriv_fun_zpow hF (-1)
  simpa using h

theorem logDeriv_num (hd : Differentiable ℂ ϕ) {j k : ℕ} {w : ℂ} (hn : num ϕ η j k w 0 ≠ 0) :
    logDeriv (num ϕ η j k w) 0 =
      if j = k then 1/2 * (logDeriv ϕ (w + ((1:ℕ) : ℂ) * η) - logDeriv ϕ (w - ((1:ℕ) : ℂ) * η)) else 0 := by
  by_cases h : j = k
  · have e : num ϕ η j k w = fun lam => chain ϕ η 1 1 w (1/2 * lam) * chain ϕ η 1 (-1) w (-(1/2) * lam) := by
      funext lam
      rw [num_chain, ite_eq_left h, show lam/2 = 1/2 * lam by ring, show -(1/2 * lam) = -(1/2) * lam by ring]
    rw [num_chain, ite_eq_left h] at hn
    simp only [zero_div, neg_zero] at hn
    have d := chain_diff (η := η) hd 1
    rw [ite_eq_left h, e, logDeriv_fun_mul (f := fun lam => chain ϕ η 1 1 w (1/2 * lam))
      (g := fun lam => chain ϕ η 1 (-1) w (-(1/2) * lam)) 0 (by simpa using left_ne_zero_of_mul hn)
      (by simpa using right_ne_zero_of_mul hn) (d _ w _).differentiableAt (d _ w _).differentiableAt,
      logDeriv_chain hd _ (left_ne_zero_of_mul hn), logDeriv_chain hd _ (right_ne_zero_of_mul hn)]
    simp only [Finset.sum_range_one]
    have a1 : w + ((1 + ((1:ℕ):ℤ) - 1 - 2 * ((0:ℕ):ℤ) : ℤ) : ℂ) * η = w + ((1:ℕ):ℂ) * η := by push_cast; ring
    have a2 : w + ((-1 + ((1:ℕ):ℤ) - 1 - 2 * ((0:ℕ):ℤ) : ℤ) : ℂ) * η = w - ((1:ℕ):ℂ) * η := by push_cast; ring
    rw [a1, a2]
    ring
  · have e : num ϕ η j k w = fun _ => 1 := by funext lam; rw [num_chain, ite_eq_right h]
    rw [ite_eq_right h, e, logDeriv_const, Pi.zero_apply]

section Derivative
variable (hd : Differentiable ℂ ϕ) (hz : ∀ u : ℂ, u.im ≠ 0 → ϕ u ≠ 0) {t : ℝ} (ht : 0 < t)
include hd hz ht

/-- ∂_λ R_j at λ = 0 for one pair, in terms of the kernels (7.2) of φ. -/
theorem hasDerivAt_Rj (j k : ℕ) (x : ℝ) : HasDerivAt (Rj ϕ (t * Complex.I) j k x)
    (Complex.I * π * (rawA ϕ t (j + k + 1 : ℕ) 0 x - rawA ϕ t (max j k - min j k + 1 : ℕ) 0 x)) 0 := by
  have hn : den ϕ (t * Complex.I) j k x 0 ≠ 0 := den_ne hz j k x (by simpa using ht)
  have h1 := hasDerivAt_logq (F := facR ϕ (t * Complex.I) j k x) ((den_diff hd j k x).differentiableAt.inv hn) (inv_ne_zero hn)
  refine h1.congr_deriv ?_
  have e : logDeriv (facR ϕ (t * Complex.I) j k x) 0 = -logDeriv (den ϕ (t * Complex.I) j k x) 0 :=
    logDeriv_fun_inv (den_diff hd j k x).differentiableAt
  rw [e, logDeriv_den hd hn, L_sub hd hz ht (n := j + k + 1) (by omega) x,
    L_sub hd hz ht (n := max j k - min j k + 1) (by omega) x]
  ring

/-- ∂_λ B_j at λ = 0 for one pair, in terms of the kernels (7.2) of φ. -/
theorem hasDerivAt_Bj (j k : ℕ) (x : ℝ) : HasDerivAt (Bj ϕ (t * Complex.I) j k x)
    (Complex.I * π * (rawA ϕ t (j + k + 1 : ℕ) 0 x - rawA ϕ t (max j k - min j k + 1 : ℕ) 0 x -
      if j = k then rawA ϕ t (1 : ℕ) 0 x else 0)) 0 := by
  have hn : den ϕ (t * Complex.I) j k x 0 ≠ 0 := den_ne hz j k x (by simpa using ht)
  have hm : num ϕ (t * Complex.I) j k x 0 ≠ 0 := num_ne hz j k x (by simpa using ht)
  have hi : DifferentiableAt ℂ (fun lam => (den ϕ (t * Complex.I) j k x lam)⁻¹) 0 := (den_diff hd j k x).differentiableAt.inv hn
  have h1 := hasDerivAt_logq (F := facB ϕ (t * Complex.I) j k x) ((num_diff hd j k x).differentiableAt.mul hi)
    (mul_ne_zero hm (inv_ne_zero hn))
  refine h1.congr_deriv ?_
  have e : logDeriv (facB ϕ (t * Complex.I) j k x) 0 =
      logDeriv (num ϕ (t * Complex.I) j k x) 0 - logDeriv (den ϕ (t * Complex.I) j k x) 0 := by
    have h2 := logDeriv_fun_mul (f := num ϕ (t * Complex.I) j k x) (g := fun lam => (den ϕ (t * Complex.I) j k x lam)⁻¹) 0 hm
      (inv_ne_zero hn) (num_diff hd j k x).differentiableAt hi
    rw [logDeriv_fun_inv (den_diff hd j k x).differentiableAt, ← sub_eq_add_neg] at h2
    exact h2
  rw [e, logDeriv_num hd hm, logDeriv_den hd hn, L_sub hd hz ht (n := j + k + 1) (by omega) x,
    L_sub hd hz ht (n := max j k - min j k + 1) (by omega) x, L_sub hd hz ht (n := 1) le_rfl x]
  split_ifs <;> ring

end Derivative

/-! ### The first line of (4.13) -/

theorem phiR_diff : Differentiable ℂ phiR := by unfold phiR; fun_prop
theorem phiT_diff : Differentiable ℂ phiT := by unfold phiT; fun_prop

theorem phiR_im (u : ℂ) (h : u.im ≠ 0) : phiR u ≠ 0 := by
  unfold phiR
  refine div_ne_zero (fun h1 => h (by rw [h1, Complex.zero_im])) two_ne_zero

theorem phiT_im (u : ℂ) (h : u.im ≠ 0) : phiT u ≠ 0 := by
  unfold phiT
  intro h1
  obtain ⟨n, hn⟩ := Complex.sin_eq_zero_iff.1 h1
  have h2 := congrArg Complex.im hn
  have h3 : (n:ℂ) * π = ((n * π : ℝ) : ℂ) := by push_cast; ring
  rw [h3, Complex.ofReal_im] at h2
  exact h (by simpa using h2)

/-- **(4.13), first line, at Δ = 1.**  For a pair of centre x₀ and dimension d = k + 1 let R_j, B_j be the logarithms of the
factors removed from e^{h_j(x)}, e^{l_j(x)} by (3.22), minus their values at λ = 0.  Then (iπ)⁻¹ ∂_λ(R_j, B_j) at λ = 0 is
(a_{j+k+1} - a_{|j-k|+1}, r_j - 1_{j=k} a_1) at x₀ - x. -/
theorem first_line_isotropic (j k : ℕ) (x₀ x : ℝ) :
    HasDerivAt (Rj phiR Complex.I j k ((x₀ - x : ℝ) : ℂ)) (Complex.I * π * (lineModel.srcR k j (x₀ - x) : ℝ)) 0 ∧
    HasDerivAt (Bj phiR Complex.I j k ((x₀ - x : ℝ) : ℂ)) (Complex.I * π * (lineModel.srcB k j (x₀ - x) : ℝ)) 0 := by
  have h1 := hasDerivAt_Rj phiR_diff phiR_im one_pos j k (x₀ - x)
  have h2 := hasDerivAt_Bj phiR_diff phiR_im one_pos j k (x₀ - x)
  have e : ∀ n : ℕ, rawA phiR 1 (n:ℤ) 0 (x₀ - x) = (lineModel.a n (x₀ - x) : ℂ) := fun n => by
    rw [rawA_line, Int.cast_natCast]; rfl
  rw [Complex.ofReal_one, one_mul, e, e] at h1 h2
  refine ⟨h1.congr_deriv ?_, h2.congr_deriv ?_⟩
  · rw [← Complex.ofReal_sub]; rfl
  · unfold Model.srcB Model.srcR
    rw [e]
    split_ifs <;> simp only [Complex.ofReal_sub, Complex.ofReal_zero]

/-- **(4.13), first line, for Δ > 1**, with η = it and t = arcosh Δ. -/
theorem first_line_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) (j k : ℕ) (x₀ x : ℝ) :
    HasDerivAt (Rj phiT (Real.arcosh Δ * Complex.I) j k ((x₀ - x : ℝ) : ℂ))
      (Complex.I * π * ((circleModel Δ hΔ).srcR k j ((x₀ - x : ℝ) : Circ) : ℝ)) 0 ∧
    HasDerivAt (Bj phiT (Real.arcosh Δ * Complex.I) j k ((x₀ - x : ℝ) : ℂ))
      (Complex.I * π * ((circleModel Δ hΔ).srcB k j ((x₀ - x : ℝ) : Circ) : ℝ)) 0 := by
  have ht := Real.arcosh_pos hΔ
  have h1 := hasDerivAt_Rj phiT_diff phiT_im ht j k (x₀ - x)
  have h2 := hasDerivAt_Bj phiT_diff phiT_im ht j k (x₀ - x)
  have e : ∀ n : ℕ, rawA phiT (Real.arcosh Δ) (n:ℤ) 0 (x₀ - x) =
      ((circleModel Δ hΔ).a n ((x₀ - x : ℝ) : Circ) : ℂ) := fun n => by
    rw [rawA_circle ht, Int.cast_natCast]; rfl
  rw [e, e] at h1 h2
  refine ⟨h1.congr_deriv ?_, h2.congr_deriv ?_⟩
  · rw [← Complex.ofReal_sub]; rfl
  · unfold Model.srcB Model.srcR
    rw [e]
    split_ifs <;> simp only [Complex.ofReal_sub, Complex.ofReal_zero]

/-! ### The second line of (4.13), and the temperature pairs -/

section Thermal
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] (M : Model X μ)

theorem srcR_even (k j : ℕ) (x : X) : M.srcR k j (-x) = M.srcR k j x := by unfold Model.srcR; rw [M.a_even, M.a_even]

theorem srcB_even (k j : ℕ) (x : X) : M.srcB k j (-x) = M.srcB k j x := by
  unfold Model.srcB; rw [srcR_even, M.a_even]

theorem KOp_shift (s : X → ℝ) (h : ℕ → X → ℝ) (j : ℕ) (x₀ x : X) :
    KOp μ s (fun i y => h i (y - x₀)) j x = KOp μ s h j (x - x₀) := by
  unfold KOp convolution
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  beta_reduce
  rw [sub_right_comm x u x₀]

/-- **(4.13), second line**, as functions of the rapidity x of the row: b'_j - (𝒦r)_j = -2·1_{j=k} s, all at x₀ - x. -/
theorem second_line {k : ℕ} (hk : 1 ≤ k) {j : ℕ} (hj : 1 ≤ j) (x₀ x : X) :
    M.srcB k j (x₀ - x) - KOp μ M.S.s (fun i y => M.srcR k i (x₀ - y)) j x =
      if j = k then -(2 * M.S.s (x₀ - x)) else 0 := by
  have h1 : (fun (i : ℕ) (y : X) => M.srcR k i (x₀ - y)) = fun i y => M.srcR k i (y - x₀) := by
    funext i y; rw [← neg_sub y x₀, srcR_even]
  rw [h1, KOp_shift, ← neg_sub x x₀, srcB_even, M.S.even]
  exact M.massiver_KOp hk hj (x - x₀)

/-- The term R_j of the temperature pairs, d = 2, ζ = 0, λ_i = 2igβ_i with β_i² = 0 and b = Σ β_i. -/
def thR (b : ℝ) (j : ℕ) (x : X) : ℝ := -(2 * π * M.g * b) * M.srcR 1 j x

/-- The term B_j of the temperature pairs. -/
def thB (b : ℝ) (j : ℕ) (x : X) : ℝ := -(2 * π * M.g * b) * M.srcB 1 j x

/-- **B - 𝒦R = 4πg b e₁ s** for the temperature pairs (07_thermal.tex:92). -/
theorem thermal_elim (b : ℝ) {j : ℕ} (hj : 1 ≤ j) (x : X) :
    thB M b j x - KOp μ M.S.s (thR M b) j x = 4 * π * M.g * b * src M.S.s j x := by
  have h1 := M.massiver_KOp le_rfl hj x
  have h2 : KOp μ M.S.s (thR M b) j x = -(2 * π * M.g * b) * KOp μ M.S.s (M.srcR 1) j x := by
    have hb : ∀ i, BM (thR M b i) := fun i => (BM.const _).mul (M.srcR_bm 1 i)
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    cases n with
    | zero => rw [KOp_one, KOp_one]; exact M.S.cv_mul_left _ _ x
    | succ n =>
      rw [KOp_succ M.S n (hb _) (hb _), KOp_succ M.S n (M.srcR_bm 1 _) (M.srcR_bm 1 _), mul_add]
      exact congrArg₂ (· + ·) (M.S.cv_mul_left _ _ x) (M.S.cv_mul_left _ _ x)
  rw [h2]
  unfold thB src
  split_ifs at h1 ⊢ <;> linear_combination (-(2 * π * M.g * b)) * h1

/-- **R_1 = 2πg b (a_1 - a_3)** for the temperature pairs (07_thermal.tex:100). -/
theorem thermal_first (b : ℝ) (x : X) : thR M b 1 x = 2 * π * M.g * b * (M.a 1 x - M.a 3 x) := by
  unfold thR Model.srcR
  rw [show 1 + 1 + 1 = 3 by rfl, show max 1 1 - min 1 1 + 1 = 1 by rfl]
  ring

/-- (s * R_1)(0) = b (e_* - 2πg a_2(0)), and 2πg a_2(0) = Δ by `delta_line`, `delta_circle`. -/
theorem thermal_value (b : ℝ) : M.S.cv (thR M b 1) 0 = b * (M.eStar - 2 * π * M.g * M.a 2 0) := by
  rw [← M.thermal_source, show thR M b 1 = fun x => 2 * π * M.g * b * (M.a 1 x - M.a 3 x) from funext (thermal_first M b),
    M.S.cv_mul_left]
  ring

/-- **The mass of C_{jk} is min(j,k)**, C_{jk} = Σ_{l<min(j,k)} a_{|j-k|+2l+1}. -/
theorem mass_Ck (j k : ℕ) : ∫ x, Axis.Ck M j k x ∂μ = (min j k : ℕ) := by
  unfold Axis.Ck
  rw [integral_finsetSum _ fun l _ => M.a_int _, Finset.sum_congr rfl fun l _ => M.a_mass _, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]

end Thermal

/-- The derivatives in β at 0 of R_j and B_j for a temperature pair at Δ = 1: k = 1, x₀ = 0 and λ = 2igβ, g = 1. -/
theorem thermal_isotropic (j : ℕ) (x : ℝ) :
    HasDerivAt (fun β : ℂ => Rj phiR Complex.I j 1 ((0 - x : ℝ) : ℂ) (2 * Complex.I * lineModel.g * β))
      (thR lineModel 1 j x) 0 ∧
    HasDerivAt (fun β : ℂ => Bj phiR Complex.I j 1 ((0 - x : ℝ) : ℂ) (2 * Complex.I * lineModel.g * β))
      (thB lineModel 1 j x) 0 := by
  obtain ⟨h1, h2⟩ := first_line_isotropic j 1 0 x
  have h3 : HasDerivAt (fun β : ℂ => 2 * Complex.I * lineModel.g * β) (2 * Complex.I * lineModel.g) 0 := by
    simpa using (hasDerivAt_id (0:ℂ)).const_mul (2 * Complex.I * (lineModel.g : ℂ))
  refine ⟨(h1.comp_of_eq 0 h3 (mul_zero _).symm).congr_deriv ?_, (h2.comp_of_eq 0 h3 (mul_zero _).symm).congr_deriv ?_⟩
  · rw [zero_sub, srcR_even]
    unfold thR
    push_cast
    linear_combination (2 * π * lineModel.g * lineModel.srcR 1 j x) * Complex.I_sq
  · rw [zero_sub, srcB_even]
    unfold thB
    push_cast
    linear_combination (2 * π * lineModel.g * lineModel.srcB 1 j x) * Complex.I_sq

/-- The derivatives in β at 0 of R_j and B_j for a temperature pair for Δ > 1: k = 1, x₀ = 0 and λ = 2igβ, g = sinh t. -/
theorem thermal_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) (j : ℕ) (x : ℝ) :
    HasDerivAt (fun β : ℂ => Rj phiT (Real.arcosh Δ * Complex.I) j 1 ((0 - x : ℝ) : ℂ)
      (2 * Complex.I * (circleModel Δ hΔ).g * β)) (thR (circleModel Δ hΔ) 1 j (x : Circ)) 0 ∧
    HasDerivAt (fun β : ℂ => Bj phiT (Real.arcosh Δ * Complex.I) j 1 ((0 - x : ℝ) : ℂ)
      (2 * Complex.I * (circleModel Δ hΔ).g * β)) (thB (circleModel Δ hΔ) 1 j (x : Circ)) 0 := by
  obtain ⟨h1, h2⟩ := first_line_easyAxis hΔ j 1 0 x
  generalize circleModel Δ hΔ = M at h1 h2 ⊢
  have h3 : HasDerivAt (fun β : ℂ => 2 * Complex.I * M.g * β) (2 * Complex.I * M.g) 0 := by
    simpa using (hasDerivAt_id (0:ℂ)).const_mul (2 * Complex.I * (M.g : ℂ))
  refine ⟨(h1.comp_of_eq 0 h3 (mul_zero _).symm).congr_deriv ?_, (h2.comp_of_eq 0 h3 (mul_zero _).symm).congr_deriv ?_⟩
  · rw [zero_sub, AddCircle.coe_neg, srcR_even]
    unfold thR
    push_cast
    linear_combination (2 * π * M.g * M.srcR 1 j (x : Circ)) * Complex.I_sq
  · rw [zero_sub, AddCircle.coe_neg, srcB_even]
    unfold thB
    push_cast
    linear_combination (2 * π * M.g * M.srcB 1 j (x : Circ)) * Complex.I_sq

#print axioms quotR_eq
#print axioms quotB_eq
#print axioms Rj_eq_quot
#print axioms first_line_isotropic
#print axioms first_line_easyAxis
#print axioms second_line
#print axioms thermal_elim
#print axioms thermal_first
#print axioms thermal_value
#print axioms thermal_isotropic
#print axioms thermal_easyAxis
#print axioms mass_Ck
end XXZ.AnnalsGibbs.TBA.Column
end
