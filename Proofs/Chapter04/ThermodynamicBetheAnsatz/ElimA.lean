import AnnalsGibbs.ClaudeTBASrcD
import AnnalsGibbs.ClaudeTBAShift
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds

/-!
The elimination (4.12) of Section 4.2 for Δ ≥ 1 (07_thermal.tex:36-56), from the relations of the finite chain.

Finitely many pairs of dimensions k_ν + 1 and real centres c_ν have complex displacements λ_ν.  `FusionData` collects what is used
about the transfer eigenvalues 𝒯_D(λ; y) and the reduced ones 𝒯̃_D(λ; y) for λ near 0: 𝒯_1 of (3.20), the fusion relation (3.21)
with v = 1, the entire quotients (3.22), the values (3.23) at λ = 0, and the bound of 07_thermal.tex:14-33, by which every ratio
𝒯̃_D(λ; y)/𝒯̃_D(0; y) lies within 1/2 of one in the closed strip |Im y| ≤ t, uniformly in D.  For Δ > 1 also the period 2π of 𝒯_D
is used.

Everything else is derived here: 𝒯̃_1 = 1, the cancellation of the common factors in e^{l_j} and e^{h_j}, the product (4.11)
and the absence of zeros of 𝒯̃_D(0; y) in the closed strip, the initial values χ_j χ_{j+2} and χ_{j+1}², the smallness of the
logarithms of the removed factors, uniform in the row and in the rapidity, the holomorphy and the bound of G_D = δ log 𝒯̃_D,
and with the shift formula (3.25) the relations (4.12).  The last part contains the first derivatives of R_j and B_j in the
displacements, (4.13), and their values for the temperature pairs.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Column
open Raw

variable {ϕ : ℂ → ℂ} {η : ℂ}

/-! ### Logarithms of bounded size -/

/-- q has a logarithm of modulus at most a. -/
def LogLe (q : ℂ) (a : ℝ) : Prop := ∃ S : ℂ, Complex.exp S = q ∧ ‖S‖ ≤ a

namespace LogLe
variable {p q : ℂ} {a b : ℝ}

theorem one : LogLe 1 0 := ⟨0, Complex.exp_zero, by simp⟩

theorem mul (hp : LogLe p a) (hq : LogLe q b) : LogLe (p * q) (a + b) := by
  obtain ⟨S, hS, h1⟩ := hp
  obtain ⟨S', hS', h2⟩ := hq
  exact ⟨S + S', by rw [Complex.exp_add, hS, hS'], (norm_add_le _ _).trans (add_le_add h1 h2)⟩

theorem inv (hp : LogLe p a) : LogLe p⁻¹ a := by
  obtain ⟨S, hS, h1⟩ := hp
  exact ⟨-S, by rw [Complex.exp_neg, hS], by rwa [norm_neg]⟩

theorem mono (hp : LogLe p a) (h : a ≤ b) : LogLe p b := hp.imp fun _ hS => ⟨hS.1, hS.2.trans h⟩

theorem prod {ι : Type*} (s : Finset ι) {f : ι → ℂ} {a : ι → ℝ} (h : ∀ i ∈ s, LogLe (f i) (a i)) :
    LogLe (∏ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem ne_zero (hp : LogLe p a) : p ≠ 0 := by
  obtain ⟨S, hS, -⟩ := hp
  rw [← hS]; exact Complex.exp_ne_zero S

theorem log_eq {S : ℂ} (h : ‖S‖ < π) : Complex.log (Complex.exp S) = S := by
  have h1 := (Complex.abs_im_le_norm S).trans_lt h
  exact Complex.log_exp (abs_lt.1 h1).1 (abs_lt.1 h1).2.le

/-- For a < π this logarithm is the principal one. -/
theorem log_le (hp : LogLe p a) (ha : a < π) : ‖Complex.log p‖ ≤ a := by
  obtain ⟨S, hS, h1⟩ := hp
  rw [← hS, log_eq (h1.trans_lt ha)]; exact h1

theorem exp_log (hp : LogLe p a) : Complex.exp (Complex.log p) = p := Complex.exp_log hp.ne_zero

theorem of_near {ε : ℝ} (h : ‖q - 1‖ ≤ ε) (hε : ε ≤ 1/2) : LogLe q (3/2 * ε) := by
  have h1 : ‖q - 1‖ ≤ 1/2 := h.trans hε
  have h2 := Complex.norm_log_one_add_half_le_self h1
  rw [add_sub_cancel] at h2
  refine ⟨Complex.log q, Complex.exp_log fun h0 => ?_, h2.trans (by linarith)⟩
  rw [h0, zero_sub, norm_neg, norm_one] at h1
  norm_num at h1

theorem slit (hp : LogLe p a) (ha : a ≤ 1) : p ∈ Complex.slitPlane := by
  obtain ⟨S, hS, h1⟩ := hp
  refine Or.inl ?_
  rw [← hS, Complex.exp_re]
  have h2 := (Complex.abs_im_le_norm S).trans (h1.trans ha)
  have h3 : 1 < π / 2 := by linarith [Real.pi_gt_three]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.1 h2).1], by linarith [(abs_le.1 h2).2]⟩)

end LogLe

/-! ### The scalar factors for small displacements -/

/-- φ(u+μ)/φ(u) tends to 1 as μ → 0, uniformly for |Im u| ≥ t. -/
def Small (ϕ : ℂ → ℂ) (t : ℝ) : Prop :=
  ∀ ε > 0, ∃ ρ > 0, ∀ u μ : ℂ, t ≤ |u.im| → ‖μ‖ < ρ → ‖ϕ (u + μ) / ϕ u - 1‖ ≤ ε

theorem small_R {t : ℝ} (ht : 0 < t) : Small phiR t := by
  intro ε hε
  refine ⟨ε * t, by positivity, fun u μ hu hμ => ?_⟩
  have h1 : t ≤ ‖u‖ := hu.trans (Complex.abs_im_le_norm u)
  have h0 : u ≠ 0 := norm_pos_iff.1 (ht.trans_le h1)
  have e : phiR (u + μ) / phiR u - 1 = μ / u := by unfold phiR; field_simp; ring
  rw [e, norm_div, div_le_iff₀ (norm_pos_iff.2 h0)]
  nlinarith

theorem norm_cot_le (z : ℂ) {s : ℝ} (hs : 0 < s) (hz : s ≤ |z.im|) :
    ‖Complex.cos z / Complex.sin z‖ ≤ 1 + 1 / Real.sinh s := by
  have e1 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by rw [Complex.norm_exp]; simp
  have e2 : ‖Complex.exp (-z * Complex.I)‖ = Real.exp z.im := by rw [Complex.norm_exp]; simp
  have hc : ‖Complex.cos z‖ ≤ Real.cosh z.im := by
    unfold Complex.cos
    rw [norm_div, Complex.norm_two, Real.cosh_eq]
    have := norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))
    rw [e1, e2] at this
    linarith
  have hS : |Real.sinh z.im| ≤ ‖Complex.sin z‖ := by
    unfold Complex.sin
    rw [norm_div, Complex.norm_two, norm_mul, Complex.norm_I, mul_one, Real.sinh_eq]
    have := abs_norm_sub_norm_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))
    rw [e1, e2] at this
    rw [abs_div, abs_two]
    linarith
  have h1 : Real.sinh s ≤ |Real.sinh z.im| := by rw [Real.abs_sinh]; exact Real.sinh_le_sinh.2 hz
  have h0 : 0 < Real.sinh s := Real.sinh_pos_iff.2 hs
  have h2 : Real.cosh z.im ≤ |Real.sinh z.im| + 1 := by
    have h3 := Real.cosh_sq z.im
    have h4 := sq_abs (Real.sinh z.im)
    have h5 := abs_nonneg (Real.sinh z.im)
    nlinarith [Real.cosh_pos z.im]
  have h6 : 0 < ‖Complex.sin z‖ := h0.trans_le (h1.trans hS)
  rw [norm_div, div_le_iff₀ h6]
  have h7 : 1 ≤ 1 / Real.sinh s * ‖Complex.sin z‖ := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ h0, one_mul]; exact h1.trans hS
  linarith

theorem small_T {t : ℝ} (ht : 0 < t) : Small phiT t := by
  intro ε hε
  set K := 1 + 1 / Real.sinh (t/2) with hK
  have hK0 : 0 < K := by have := Real.sinh_pos_iff.2 (half_pos ht); positivity
  have hc : Continuous fun μ : ℂ => ‖Complex.cos (μ/2) - 1‖ + K * ‖Complex.sin (μ/2)‖ := by fun_prop
  obtain ⟨ρ, hρ, h⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := 0)) ε hε
  refine ⟨ρ, hρ, fun u μ hu hμ => ?_⟩
  have h1 := h (x := μ) (by simpa using hμ)
  simp only [zero_div, Complex.cos_zero, sub_self, norm_zero, Complex.sin_zero, mul_zero, add_zero, Real.dist_eq, sub_zero] at h1
  have h2 := (le_abs_self _).trans h1.le
  have h3 : (u/2).im = u.im / 2 := by simp
  have h4 : t/2 ≤ |(u/2).im| := by rw [h3, abs_div, abs_two]; linarith
  have h5 := norm_cot_le (u/2) (half_pos ht) h4
  have h6 : Complex.sin (u/2) ≠ 0 := phiT_im u fun h7 => by rw [h7, abs_zero] at hu; linarith
  have e : phiT (u + μ) / phiT u - 1 = (Complex.cos (μ/2) - 1) + Complex.cos (u/2) / Complex.sin (u/2) * Complex.sin (μ/2) := by
    unfold phiT
    rw [add_div, Complex.sin_add]
    field_simp
    ring
  rw [e]
  refine (norm_add_le _ _).trans (le_trans ?_ h2)
  rw [norm_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h5 (norm_nonneg _))

theorem chain_ratio {t : ℝ} (ht : 0 < t) {ε ρ : ℝ}
    (h : ∀ u μ : ℂ, t ≤ |u.im| → ‖μ‖ < ρ → ‖ϕ (u + μ) / ϕ u - 1‖ ≤ ε) (hε : ε ≤ 1/2) {m : ℕ} {n : ℤ}
    (hn : ∀ i : ℕ, i < m → n + m - 1 - 2 * i ≠ 0) (x : ℝ) {μ : ℂ} (hμ : ‖μ‖ < ρ) :
    LogLe (chain ϕ (t * Complex.I) m n x μ / chain ϕ (t * Complex.I) m n x 0) (m * (3/2 * ε)) := by
  unfold chain
  rw [← Finset.prod_div_distrib]
  have h1 := LogLe.prod (range m) (a := fun _ => 3/2 * ε)
    (f := fun i => ϕ (x + μ + ((n + m - 1 - 2 * i : ℤ) : ℂ) * (t * Complex.I)) /
      ϕ (x + 0 + ((n + m - 1 - 2 * i : ℤ) : ℂ) * (t * Complex.I))) fun i hi => ?_
  · simpa using h1
  · have h2 := hn i (Finset.mem_range.1 hi)
    generalize n + m - 1 - 2 * (i:ℤ) = q at h2 ⊢
    have h3 : (1:ℝ) ≤ |(q:ℝ)| := by exact_mod_cast Int.one_le_abs h2
    have h4 := h (x + 0 + (q:ℂ) * (t * Complex.I)) μ ?_ hμ
    · rw [show (x:ℂ) + 0 + (q:ℂ) * (t * Complex.I) + μ = x + μ + (q:ℂ) * (t * Complex.I) by ring] at h4
      exact LogLe.of_near h4 hε
    · have h5 : ((x:ℂ) + 0 + (q:ℂ) * (t * Complex.I)).im = q * t := by simp
      rw [h5, abs_mul, abs_of_pos ht]
      nlinarith

/-- For a fixed dimension k + 1 the logarithms of the removed factors, minus their values at λ = 0, are small for small λ,
uniformly in the row j and in the real rapidity. -/
theorem fac_small {t : ℝ} (ht : 0 < t) (hs : Small ϕ t) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ lam in 𝓝 (0:ℂ), ∀ (j : ℕ) (x : ℝ),
      LogLe (facR ϕ (t * Complex.I) j k x lam / facR ϕ (t * Complex.I) j k x 0) ε ∧
      LogLe (facB ϕ (t * Complex.I) j k x lam / facB ϕ (t * Complex.I) j k x 0) ε := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨δ, hδ, h1, h2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ (6 * k + 3) * δ ≤ ε := by
    refine ⟨min (1/2) (ε / (6*k+3)), by positivity, min_le_left _ _, ?_⟩
    calc (6*(k:ℝ)+3) * min (1/2) (ε/(6*k+3)) ≤ (6*k+3) * (ε/(6*k+3)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε := by field_simp
  obtain ⟨ρ, hρ, h⟩ := hs δ hδ
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) hρ] with lam hl j x
  have hl' : ‖lam‖ < ρ := by simpa using hl
  have l1 : ‖lam/2‖ < ρ := by rw [norm_div, Complex.norm_two]; linarith [norm_nonneg lam]
  have l2 : ‖-(lam/2)‖ < ρ := by rwa [norm_neg]
  have hm : ((min j k : ℕ):ℝ) ≤ k := by exact_mod_cast min_le_right j k
  have hden : LogLe (den ϕ (t * Complex.I) j k x lam / den ϕ (t * Complex.I) j k x 0) (6 * k * δ) := by
    rw [den_chain, den_chain, zero_div, neg_zero, mul_div_mul_comm, mul_div_mul_comm, mul_div_mul_comm]
    have c1 := chain_ratio ht h h1 (m := min j k) (n := 1 + (max j k + 1 : ℕ)) (fun i hi => by push_cast; omega) x l1
    have c2 := chain_ratio ht h h1 (m := min j k) (n := 1 - (max j k + 1 : ℕ)) (fun i hi => by push_cast; omega) x l1
    have c3 := chain_ratio ht h h1 (m := min j k) (n := -1 + (max j k + 1 : ℕ)) (fun i hi => by push_cast; omega) x l2
    have c4 := chain_ratio ht h h1 (m := min j k) (n := -1 - (max j k + 1 : ℕ)) (fun i hi => by push_cast; omega) x l2
    refine ((c1.mul c2).mul (c3.mul c4)).mono ?_
    nlinarith
  have hnum : LogLe (num ϕ (t * Complex.I) j k x lam / num ϕ (t * Complex.I) j k x 0) (3 * δ) := by
    rw [num_chain, num_chain, zero_div, neg_zero]
    split_ifs
    · rw [mul_div_mul_comm]
      have c1 := chain_ratio ht h h1 (m := 1) (n := 1) (fun i hi => by push_cast; omega) x l1
      have c2 := chain_ratio ht h h1 (m := 1) (n := -1) (fun i hi => by push_cast; omega) x l2
      exact (c1.mul c2).mono (by push_cast; linarith)
    · rw [div_one]; exact LogLe.one.mono (by positivity)
  constructor
  · have e : facR ϕ (t * Complex.I) j k x lam / facR ϕ (t * Complex.I) j k x 0 =
        (den ϕ (t * Complex.I) j k x lam / den ϕ (t * Complex.I) j k x 0)⁻¹ := by
      unfold facR; rw [inv_div_inv, inv_div]
    rw [e]; exact hden.inv.mono (by nlinarith)
  · have e : facB ϕ (t * Complex.I) j k x lam / facB ϕ (t * Complex.I) j k x 0 =
        num ϕ (t * Complex.I) j k x lam / num ϕ (t * Complex.I) j k x 0 *
          (den ϕ (t * Complex.I) j k x lam / den ϕ (t * Complex.I) j k x 0)⁻¹ := by
      unfold facB; rw [mul_div_mul_comm, inv_div_inv, inv_div]
    rw [e]; exact (hnum.mul hden.inv).mono (by nlinarith)

/-! ### Values at zero displacement -/

theorem Qs_refl (l : ℕ) (u : ℂ) : Qs ϕ η l u = ∏ i ∈ range l, ϕ (u - ((l:ℂ) - 1 - 2 * (i:ℂ)) * η) := by
  unfold Qs
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  congr 1
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast; ring

/-- The product (4.11) of one pair of dimension d at level D, w = ζ - y. -/
def resid (ϕ : ℂ → ℂ) (η : ℂ) (d D : ℕ) (w : ℂ) : ℂ :=
  ∏ l ∈ Finset.Icc 1 (min d D - 1), ϕ (w + ((d:ℂ) + D - 2 * l) * η) * ϕ (w - ((d:ℂ) + D - 2 * l) * η)

theorem resid_eq (d D : ℕ) (w : ℂ) : resid ϕ η d D w =
    Qs ϕ η (min d D - 1) (w + (max d D : ℕ) * η) * Qs ϕ η (min d D - 1) (w - (max d D : ℕ) * η) := by
  rcases Nat.eq_zero_or_pos (min d D) with h | h
  · unfold resid; rw [h]; simp [Qs]
  rw [Qs_refl _ (w - _)]
  unfold resid Qs
  rw [← Finset.prod_mul_distrib, Finset.range_eq_Ico, Finset.prod_Ico_eq_prod_range]
  have e0 : Finset.Icc 1 (min d D - 1) = Finset.Ico 1 (min d D) := by ext l; simp; omega
  rw [e0, Finset.prod_Ico_eq_prod_range, Nat.sub_zero]
  refine Finset.prod_congr rfl fun i _ => ?_
  have e1 : (d:ℂ) + D = (max d D : ℕ) + (min d D : ℕ) := by exact_mod_cast (max_add_min d D).symm
  have e2 : ((min d D - 1 : ℕ):ℂ) = (min d D : ℕ) - 1 := by rw [Nat.cast_sub h]; push_cast; ring
  rw [e1, e2]
  congr 2 <;> · push_cast; ring

/-- Cancelling (3.22) from (3.23) for one pair leaves the product (4.11). -/
theorem vac_split (k : ℕ) {D : ℕ} (hD : 1 ≤ D) (w : ℂ) : Qs ϕ η k (w + D * η) * Qs ϕ η k (w - D * η) =
    resid ϕ η (k+1) D w * rem ϕ η (k+1) D w 0 := by
  rw [resid_eq]
  unfold rem two
  rw [zero_div, add_zero]
  rcases le_or_gt (k+1) D with h | h
  · rw [min_eq_left h, max_eq_right h, show k + 1 - 1 = k by omega, show k + 1 - D = 0 by omega, Qs_zero, Qs_zero]
    ring
  · obtain ⟨m, rfl⟩ : ∃ m, D = m + 1 := ⟨D - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n, k = m + n := ⟨k - m, by omega⟩
    rw [min_eq_right h.le, max_eq_left h.le, show m + 1 - 1 = m by omega, show m + n + 1 - (m + 1) = n by omega,
      Qs_add m n (w + _), show m + n = n + m by omega, Qs_add n m (w - _)]
    have e1 : w + ((m+1:ℕ):ℂ) * η + n * η = w + ((n+m+1:ℕ):ℂ) * η := by push_cast; ring
    have e2 : w + ((m+1:ℕ):ℂ) * η - m * η = w + η := by push_cast; ring
    have e3 : w - ((m+1:ℕ):ℂ) * η + m * η = w - η := by push_cast; ring
    have e4 : w - ((m+1:ℕ):ℂ) * η - n * η = w - ((n+m+1:ℕ):ℂ) * η := by push_cast; ring
    rw [e1, e2, e3, e4]
    ring

/-- The shifts in (4.11) have size at least 2t, so the product has no zero for |Im w| ≤ t. -/
theorem resid_ne {t : ℝ} (ht : 0 < t) (hz : ∀ u : ℂ, u.im ≠ 0 → ϕ u ≠ 0) (d D : ℕ) {w : ℂ} (hw : |w.im| ≤ t) :
    resid ϕ (t * Complex.I) d D w ≠ 0 := by
  unfold resid
  refine Finset.prod_ne_zero_iff.2 fun l hl => ?_
  have hl' := Finset.mem_Icc.1 hl
  have h1 : (2:ℝ) ≤ (d:ℝ) + D - 2 * l := by
    have : 2 + 2 * l ≤ d + D := by omega
    have : (2:ℝ) + 2 * l ≤ d + D := by exact_mod_cast this
    linarith
  have h2 := abs_le.1 hw
  have e1 : (w + ((d:ℂ) + D - 2 * l) * (t * Complex.I)).im = w.im + ((d:ℝ) + D - 2 * l) * t := by simp
  have e2 : (w - ((d:ℂ) + D - 2 * l) * (t * Complex.I)).im = w.im - ((d:ℝ) + D - 2 * l) * t := by simp
  refine mul_ne_zero (hz _ ?_) (hz _ ?_)
  · rw [e1]; nlinarith
  · rw [e2]; nlinarith

/-! ### Cancelling common factors -/

/-- Large imaginary parts. -/
def up : Filter ℂ := comap Complex.im atTop

instance : NeBot up := atTop_neBot.comap_of_surj Complex.im_surjective

theorem up_gt (M : ℝ) : ∀ᶠ y in up, M < y.im := (eventually_gt_atTop M).comap _

theorem Qs_up {t : ℝ} (hz : ∀ u : ℂ, u.im ≠ 0 → ϕ u ≠ 0) (l : ℕ) (a : ℂ) :
    ∀ᶠ y in up, Qs ϕ (t * Complex.I) l (a - y) ≠ 0 := by
  unfold Qs
  simp only [Finset.prod_ne_zero_iff]
  refine (Filter.eventually_all_finset (range l)).2 fun i _ => ?_
  filter_upwards [up_gt (a.im + ((l:ℝ) - 1 - 2 * i) * t)] with y hy
  refine hz _ ?_
  have e : (a - y + ((l:ℂ) - 1 - 2 * (i:ℂ)) * (t * Complex.I)).im = a.im - y.im + ((l:ℝ) - 1 - 2 * i) * t := by simp
  rw [e]
  exact fun h => by linarith

/-- Two entire functions that agree after multiplication by a function without zeros far up in the plane are equal. -/
theorem cancel_entire {f g P : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hP : Continuous P)
    (h0 : ∀ᶠ y in up, P y ≠ 0) (h : ∀ y, f y * P y = g y * P y) (y : ℂ) : f y = g y := by
  obtain ⟨y₀, hy₀⟩ := h0.exists
  refine congrFun (AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := y₀) (fun z _ => hf.analyticAt z)
    (fun z _ => hg.analyticAt z) ?_) y
  filter_upwards [hP.continuousAt.eventually_ne hy₀] with y hy
  exact mul_right_cancel₀ hy (h y)

theorem Qs_diff (hd : Differentiable ℂ ϕ) (l : ℕ) : Differentiable ℂ (Qs ϕ η l) := by unfold Qs; fun_prop

/-! ### The reduced eigenvalues -/

section Pairs
variable {ι : Type*} [Fintype ι]

/-- The product over the pairs ν, of dimension k_ν + 1, centre c_ν and displacement λ_ν, of the factors removed from 𝒯_D(y)
in (3.22). -/
def remP (ϕ : ℂ → ℂ) (η : ℂ) (k : ι → ℕ) (c : ι → ℝ) (D : ℕ) (lam : ι → ℂ) (y : ℂ) : ℂ :=
  ∏ ν, rem ϕ η (k ν + 1) D (c ν - y) (lam ν)

/-- The denominators of Section 4.2 after the cancellation, over all pairs. -/
def denP (ϕ : ℂ → ℂ) (η : ℂ) (k : ι → ℕ) (c : ι → ℝ) (j : ℕ) (lam : ι → ℂ) (y : ℂ) : ℂ :=
  ∏ ν, den ϕ η j (k ν) (c ν - y) (lam ν)

/-- The numerators that remain in e^{l_j}, over all pairs. -/
def numP (ϕ : ℂ → ℂ) (η : ℂ) (k : ι → ℕ) (c : ι → ℝ) (j : ℕ) (lam : ι → ℂ) (y : ℂ) : ℂ :=
  ∏ ν, num ϕ η j (k ν) (c ν - y) (lam ν)

variable {k : ι → ℕ} {c : ι → ℝ}

theorem remP_diff (hd : Differentiable ℂ ϕ) (D : ℕ) (lam : ι → ℂ) : Differentiable ℂ (remP ϕ η k c D lam) := by
  unfold remP rem two Qs; fun_prop

theorem denP_diff (hd : Differentiable ℂ ϕ) (j : ℕ) (lam : ι → ℂ) : Differentiable ℂ (denP ϕ η k c j lam) := by
  unfold denP den two Qs; fun_prop

theorem numP_diff (hd : Differentiable ℂ ϕ) (j : ℕ) (lam : ι → ℂ) : Differentiable ℂ (numP ϕ η k c j lam) := by
  unfold numP
  refine Differentiable.fun_finsetProd fun ν _ => ?_
  unfold num two
  split_ifs <;> fun_prop

theorem remP_up {t : ℝ} (hz : ∀ u : ℂ, u.im ≠ 0 → ϕ u ≠ 0) (D : ℕ) (lam : ι → ℂ) (b : ℂ) :
    ∀ᶠ y in up, remP ϕ (t * Complex.I) k c D lam (y + b) ≠ 0 := by
  unfold remP
  simp only [Finset.prod_ne_zero_iff]
  refine (Filter.eventually_all_finset Finset.univ).2 fun ν _ => ?_
  filter_upwards [Qs_up (t := t) hz (k ν + 1 - D) (c ν - b + (t * Complex.I + lam ν/2)),
    Qs_up (t := t) hz (k ν + 1 - D) (c ν - b - (t * Complex.I + lam ν/2))] with y h1 h2
  unfold rem two
  refine mul_ne_zero ?_ ?_
  · rwa [show (c ν:ℂ) - (y + b) + (t * Complex.I + lam ν/2) = c ν - b + (t * Complex.I + lam ν/2) - y by ring]
  · rwa [show (c ν:ℂ) - (y + b) - (t * Complex.I + lam ν/2) = c ν - b - (t * Complex.I + lam ν/2) - y by ring]

theorem cancel_RP (j : ℕ) (lam : ι → ℂ) (y : ℂ) :
    remP ϕ η k c (j+1) lam (y + η) * remP ϕ η k c (j+1) lam (y - η) * denP ϕ η k c j lam y =
      remP ϕ η k c 1 lam (y + (j+1:ℕ) * η) * remP ϕ η k c 1 lam (y - (j+1:ℕ) * η) := by
  unfold remP denP
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ν _ => ?_
  have h := cancel_R (ϕ := ϕ) (η := η) j (k ν) (c ν - y) (lam ν)
  rwa [sub_sub, sub_sub, sub_add, sub_add] at h

theorem cancel_BP (j : ℕ) (lam : ι → ℂ) (y : ℂ) :
    remP ϕ η k c j lam y * remP ϕ η k c (j+2) lam y * denP ϕ η k c j lam y =
      remP ϕ η k c 1 lam (y + (j+1:ℕ) * η) * remP ϕ η k c 1 lam (y - (j+1:ℕ) * η) * numP ϕ η k c j lam y := by
  unfold remP denP numP
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ν _ => ?_
  have h := cancel_B (ϕ := ϕ) (η := η) j (k ν) (c ν - y) (lam ν)
  rwa [sub_sub, sub_add] at h

theorem prod_facR (j : ℕ) (lam : ι → ℂ) (y : ℂ) :
    ∏ ν, facR ϕ η j (k ν) (c ν - y) (lam ν) = (denP ϕ η k c j lam y)⁻¹ := by
  unfold facR denP; rw [Finset.prod_inv_distrib]

theorem prod_facB (j : ℕ) (lam : ι → ℂ) (y : ℂ) :
    ∏ ν, facB ϕ η j (k ν) (c ν - y) (lam ν) = numP ϕ η k c j lam y * (denP ϕ η k c j lam y)⁻¹ := by
  unfold facB numP; rw [Finset.prod_mul_distrib, ← prod_facR]; rfl

/-- What Section 4.2 uses from the finite chain.  For the displacements λ in a neighbourhood U of 0, 𝒯_D(λ; y) is the transfer
eigenvalue of dimension D for the pairs ν of dimension k_ν + 1 and real centre c_ν, with phases zero, η = it and the field z, and
𝒯̃_D(λ; y) is the reduced one.  The fields are, in this order, (3.20) for 𝒯_1, (3.21) with v = 1, (3.22), (3.23), and the bound of
07_thermal.tex:14-33 on the ratios of the reduced eigenvalues to their values at λ = 0, uniform in D and in the closed strip. -/
structure FusionData (ϕ : ℂ → ℂ) (t z : ℝ) (k : ι → ℕ) (c : ι → ℝ) (U : Set (ι → ℂ))
    (T Tr : ℕ → (ι → ℂ) → ℂ → ℂ) : Prop where
  nhds : U ∈ 𝓝 0
  first : ∀ lam ∈ U, ∀ y, T 1 lam y = remP ϕ (t * Complex.I) k c 1 lam y
  fusion : ∀ lam ∈ U, ∀ D : ℕ, 2 ≤ D → ∀ y, T D lam (y + t * Complex.I) * T D lam (y - t * Complex.I) =
    T (D+1) lam y * T (D-1) lam y + T 1 lam (y + D * (t * Complex.I)) * T 1 lam (y - D * (t * Complex.I))
  reduced : ∀ lam ∈ U, ∀ D, 1 ≤ D → ∀ y, T D lam y = Tr D lam y * remP ϕ (t * Complex.I) k c D lam y
  entire : ∀ lam ∈ U, ∀ D, 1 ≤ D → Differentiable ℂ (Tr D lam)
  vacuum : ∀ D : ℕ, 1 ≤ D → ∀ y, T D 0 y = chi z D *
    ∏ ν, Qs ϕ (t * Complex.I) (k ν) (c ν - y + D * (t * Complex.I)) * Qs ϕ (t * Complex.I) (k ν) (c ν - y - D * (t * Complex.I))
  near : ∀ lam ∈ U, ∀ D, 1 ≤ D → ∀ y : ℂ, |y.im| ≤ t → ‖Tr D lam y / Tr D 0 y - 1‖ ≤ 1/2

/-- e^{l_j(x)} = 𝒯_j(x) 𝒯_{j+2}(x)/(𝒯_1(x + (j+1)η) 𝒯_1(x - (j+1)η)) after the cancellation of the common factors. -/
def el (ϕ : ℂ → ℂ) (η : ℂ) (k : ι → ℕ) (c : ι → ℝ) (Tr : ℕ → (ι → ℂ) → ℂ → ℂ) (j : ℕ) (lam : ι → ℂ) (x : ℂ) : ℂ :=
  Tr j lam x * Tr (j+2) lam x * ∏ ν, facB ϕ η j (k ν) (c ν - x) (lam ν)

/-- Λ = 𝒯_2(y)/(∏ Q*_{d-2}(r) ∏ G_d(ζ)) at y = 0 after the cancellation, G_d(ζ) = φ(ζ + dη) φ(ζ - dη), (3.20). -/
def LamV (ϕ : ℂ → ℂ) (η : ℂ) (k : ι → ℕ) (c : ι → ℝ) (Tr : ℕ → (ι → ℂ) → ℂ → ℂ) (lam : ι → ℂ) : ℂ :=
  Tr 2 lam 0 / ∏ ν, ϕ (c ν + (k ν + 1 : ℕ) * η) * ϕ (c ν - (k ν + 1 : ℕ) * η)

theorem punct {P : ℂ → ℂ} (hP : Differentiable ℂ P) (h0 : ∀ᶠ y in up, P y ≠ 0) (x : ℂ) : ∀ᶠ y in 𝓝[≠] x, P y ≠ 0 := by
  rcases (hP.analyticAt x).eventually_eq_zero_or_eventually_ne_zero with h | h
  · obtain ⟨y, hy⟩ := h0.exists
    exact absurd (congrFun (AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := x) (fun z _ => hP.analyticAt z)
      (fun z _ => analyticAt_const (v := (0:ℂ))) h) y) hy
  · exact h

namespace FusionData
variable {t z : ℝ} {U : Set (ι → ℂ)} {T Tr : ℕ → (ι → ℂ) → ℂ → ℂ} (H : FusionData ϕ t z k c U T Tr)
  (hd : Differentiable ℂ ϕ) (hz : ∀ u : ℂ, u.im ≠ 0 → ϕ u ≠ 0)
include H hd hz

omit hd hz in
theorem zero_mem : (0 : ι → ℂ) ∈ U := mem_of_mem_nhds H.nhds

/-- 𝒯̃_1 = 1. -/
theorem Tr_one {lam : ι → ℂ} (hl : lam ∈ U) (y : ℂ) : Tr 1 lam y = 1 :=
  cancel_entire (P := remP ϕ (t * Complex.I) k c 1 lam) (H.entire lam hl 1 le_rfl) (differentiable_const 1)
    (remP_diff hd 1 lam).continuous (by simpa using remP_up (t := t) (k := k) (c := c) hz 1 lam 0)
    (fun y => by rw [← H.reduced lam hl 1 le_rfl, H.first lam hl, one_mul]) y

theorem edge_up (j : ℕ) (lam : ι → ℂ) : ∀ᶠ y in up, remP ϕ (t * Complex.I) k c 1 lam (y + (j+1:ℕ) * (t * Complex.I)) *
    remP ϕ (t * Complex.I) k c 1 lam (y - (j+1:ℕ) * (t * Complex.I)) ≠ 0 := by
  filter_upwards [remP_up (k := k) (c := c) hz 1 lam ((j+1:ℕ) * (t * Complex.I)),
    remP_up (k := k) (c := c) hz 1 lam (-((j+1:ℕ) * (t * Complex.I)))] with y h1 h2
  exact mul_ne_zero h1 (by rwa [sub_eq_add_neg])

omit H hz in
theorem edge_diff (j : ℕ) (lam : ι → ℂ) : Differentiable ℂ fun y =>
    remP ϕ (t * Complex.I) k c 1 lam (y + (j+1:ℕ) * (t * Complex.I)) *
      remP ϕ (t * Complex.I) k c 1 lam (y - (j+1:ℕ) * (t * Complex.I)) :=
  ((remP_diff hd 1 lam).comp (differentiable_id.add_const _)).mul ((remP_diff hd 1 lam).comp (differentiable_id.sub_const _))

/-- (3.21) at v = 1 for the reduced eigenvalues. -/
theorem relation {lam : ι → ℂ} (hl : lam ∈ U) {j : ℕ} (hj : 1 ≤ j) (y : ℂ) :
    Tr (j+1) lam (y + t * Complex.I) * Tr (j+1) lam (y - t * Complex.I) =
      Tr j lam y * Tr (j+2) lam y * numP ϕ (t * Complex.I) k c j lam y + denP ϕ (t * Complex.I) k c j lam y := by
  have d1 := H.entire lam hl (j+1) (by omega)
  have d2 := H.entire lam hl j hj
  have d3 := H.entire lam hl (j+2) (by omega)
  refine cancel_entire (f := fun y => Tr (j+1) lam (y + t * Complex.I) * Tr (j+1) lam (y - t * Complex.I))
    (g := fun y => Tr j lam y * Tr (j+2) lam y * numP ϕ (t * Complex.I) k c j lam y + denP ϕ (t * Complex.I) k c j lam y)
    ((d1.comp (differentiable_id.add_const _)).mul (d1.comp (differentiable_id.sub_const _)))
    (((d2.mul d3).mul (numP_diff hd j lam)).add (denP_diff hd j lam))
    (edge_diff hd j lam).continuous (H.edge_up hd hz j lam) (fun y => ?_) y
  have h1 := H.fusion lam hl (j+1) (by omega) y
  rw [H.reduced lam hl (j+1) (by omega), H.reduced lam hl (j+1) (by omega), H.reduced lam hl (j+1+1) (by omega),
    show j + 1 - 1 = j by omega, H.reduced lam hl j hj, H.first lam hl, H.first lam hl] at h1
  have h2 := cancel_RP (ϕ := ϕ) (η := t * Complex.I) (k := k) (c := c) j lam y
  have h3 := cancel_BP (ϕ := ϕ) (η := t * Complex.I) (k := k) (c := c) j lam y
  linear_combination denP ϕ (t * Complex.I) k c j lam y * h1 -
    Tr (j+1) lam (y + t * Complex.I) * Tr (j+1) lam (y - t * Complex.I) * h2 + Tr j lam y * Tr (j+2) lam y * h3

/-- e^{h_j(x)} = 1 + e^{l_j(x)} = 𝒯_{j+1}(x + η) 𝒯_{j+1}(x - η)/(𝒯_1(x + (j+1)η) 𝒯_1(x - (j+1)η)) after the cancellation. -/
theorem one_add_el {lam : ι → ℂ} (hl : lam ∈ U) {j : ℕ} (hj : 1 ≤ j) {x : ℂ} (h : denP ϕ (t * Complex.I) k c j lam x ≠ 0) :
    1 + el ϕ (t * Complex.I) k c Tr j lam x = Tr (j+1) lam (x + t * Complex.I) * Tr (j+1) lam (x - t * Complex.I) *
      ∏ ν, facR ϕ (t * Complex.I) j (k ν) (c ν - x) (lam ν) := by
  unfold el
  rw [H.relation hd hz hl hj, prod_facR, prod_facB]
  field_simp
  ring

omit hd hz in
/-- Where the denominators do not vanish, e^{l_j} is the quotient of the transfer eigenvalues. -/
theorem el_quot {lam : ι → ℂ} (hl : lam ∈ U) {j : ℕ} (hj : 1 ≤ j) {x : ℂ}
    (h : T 1 lam (x + (j+1:ℕ) * (t * Complex.I)) * T 1 lam (x - (j+1:ℕ) * (t * Complex.I)) ≠ 0) :
    el ϕ (t * Complex.I) k c Tr j lam x =
      T j lam x * T (j+2) lam x / (T 1 lam (x + (j+1:ℕ) * (t * Complex.I)) * T 1 lam (x - (j+1:ℕ) * (t * Complex.I))) := by
  rw [H.first lam hl, H.first lam hl] at h ⊢
  have h2 := cancel_RP (ϕ := ϕ) (η := t * Complex.I) (k := k) (c := c) j lam x
  have h3 := cancel_BP (ϕ := ϕ) (η := t * Complex.I) (k := k) (c := c) j lam x
  have h4 : denP ϕ (t * Complex.I) k c j lam x ≠ 0 := fun h5 => h (by rw [← h2, h5, mul_zero])
  unfold el
  rw [prod_facB, H.reduced lam hl j hj, H.reduced lam hl (j+2) (by omega), eq_div_iff h, ← div_eq_mul_inv, mul_div_assoc',
    div_mul_eq_mul_div, div_eq_iff h4]
  linear_combination -(Tr j lam x * Tr (j+2) lam x) * h3

omit hd hz in
/-- Where the denominators do not vanish, e^{h_j} = 1 + e^{l_j} is the quotient with the numerator
𝒯_{j+1}(x + η) 𝒯_{j+1}(x - η). -/
theorem one_add_el_quot {lam : ι → ℂ} (hl : lam ∈ U) {j : ℕ} (hj : 1 ≤ j) {x : ℂ}
    (h : T 1 lam (x + (j+1:ℕ) * (t * Complex.I)) * T 1 lam (x - (j+1:ℕ) * (t * Complex.I)) ≠ 0) :
    1 + el ϕ (t * Complex.I) k c Tr j lam x = T (j+1) lam (x + t * Complex.I) * T (j+1) lam (x - t * Complex.I) /
      (T 1 lam (x + (j+1:ℕ) * (t * Complex.I)) * T 1 lam (x - (j+1:ℕ) * (t * Complex.I))) := by
  have h1 := H.fusion lam hl (j+1) (by omega) x
  rw [H.el_quot hl hj h, eq_div_iff h, add_mul, div_mul_cancel₀ _ h, h1, show j + 1 - 1 = j by omega]
  ring

/-- e^{l_j(x)} is the limit of the quotient of the transfer eigenvalues, so common factors are cancelled before evaluation. -/
theorem el_tendsto {lam : ι → ℂ} (hl : lam ∈ U) {j : ℕ} (hj : 1 ≤ j) {x : ℂ} (h : denP ϕ (t * Complex.I) k c j lam x ≠ 0) :
    Tendsto (fun y => T j lam y * T (j+2) lam y /
        (T 1 lam (y + (j+1:ℕ) * (t * Complex.I)) * T 1 lam (y - (j+1:ℕ) * (t * Complex.I)))) (𝓝[≠] x)
      (𝓝 (el ϕ (t * Complex.I) k c Tr j lam x)) := by
  have h1 : ContinuousAt (el ϕ (t * Complex.I) k c Tr j lam) x := by
    have e : el ϕ (t * Complex.I) k c Tr j lam = fun y => Tr j lam y * Tr (j+2) lam y *
        (numP ϕ (t * Complex.I) k c j lam y * (denP ϕ (t * Complex.I) k c j lam y)⁻¹) := by
      funext y; unfold el; rw [prod_facB]
    rw [e]
    exact ((H.entire lam hl j hj).continuous.continuousAt.mul (H.entire lam hl (j+2) (by omega)).continuous.continuousAt).mul
      ((numP_diff hd j lam).continuous.continuousAt.mul ((denP_diff hd j lam).continuous.continuousAt.inv₀ h))
  refine (h1.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [punct (edge_diff hd j lam) (H.edge_up hd hz j lam) x] with y hy
  exact H.el_quot hl hj (by rw [H.first lam hl, H.first lam hl]; exact hy)

/-- Λ is the limit at y = 0 of 𝒯_2(y)/(∏ Q*_{d-2}(r) ∏ G_d(ζ)), (3.20). -/
theorem Lam_tendsto {lam : ι → ℂ} (hl : lam ∈ U) :
    Tendsto (fun y => T 2 lam y / (remP ϕ (t * Complex.I) k c 2 lam y *
        ∏ ν, ϕ (c ν + (k ν + 1 : ℕ) * (t * Complex.I)) * ϕ (c ν - (k ν + 1 : ℕ) * (t * Complex.I)))) (𝓝[≠] 0)
      (𝓝 (LamV ϕ (t * Complex.I) k c Tr lam)) := by
  have h1 : ContinuousAt (fun y => Tr 2 lam y /
      ∏ ν, ϕ (c ν + (k ν + 1 : ℕ) * (t * Complex.I)) * ϕ (c ν - (k ν + 1 : ℕ) * (t * Complex.I))) 0 :=
    ((H.entire lam hl 2 (by omega)).continuous.div_const _).continuousAt
  refine (h1.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [punct (remP_diff (k := k) (c := c) hd 2 lam) (by simpa using remP_up (t := t) (k := k) (c := c) hz 2 lam 0) 0]
    with y hy
  rw [H.reduced lam hl 2 (by omega), mul_comm (remP ϕ (t * Complex.I) k c 2 lam y), mul_div_mul_right _ _ hy]

/-- **(4.11)**: the reduced eigenvalues at zero displacement. -/
theorem residual {D : ℕ} (hD : 1 ≤ D) (y : ℂ) :
    Tr D 0 y = chi z D * ∏ ν, resid ϕ (t * Complex.I) (k ν + 1) D (c ν - y) := by
  refine cancel_entire (P := remP ϕ (t * Complex.I) k c D 0) (f := Tr D 0)
    (g := fun y => chi z D * ∏ ν, resid ϕ (t * Complex.I) (k ν + 1) D (c ν - y)) (H.entire 0 H.zero_mem D hD) ?_
    (remP_diff hd D 0).continuous (by simpa using remP_up (t := t) (k := k) (c := c) hz D 0 0) (fun y => ?_) y
  · unfold resid; fun_prop
  · rw [← H.reduced 0 H.zero_mem D hD, H.vacuum D hD, mul_assoc]
    unfold remP
    rw [← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun ν _ => vac_split (k ν) hD _

/-- The reduced eigenvalues at zero displacement have no zero in the closed strip. -/
theorem Tr_ne (ht : 0 < t) {D : ℕ} (hD : 1 ≤ D) {y : ℂ} (hy : |y.im| ≤ t) : Tr D 0 y ≠ 0 := by
  rw [H.residual hd hz hD]
  refine mul_ne_zero (Complex.ofReal_ne_zero.2 (chi_pos z hD).ne') (Finset.prod_ne_zero_iff.2 fun ν _ => resid_ne ht hz _ _ ?_)
  simpa using hy

/-- The initial value e^{l_j^0} = χ_j χ_{j+2}. -/
theorem el_zero {j : ℕ} (hj : 1 ≤ j) {x : ℂ} (h : denP ϕ (t * Complex.I) k c j 0 x ≠ 0) :
    el ϕ (t * Complex.I) k c Tr j 0 x = ((chi z j * chi z (j+2) : ℝ) : ℂ) := by
  have h0 := H.zero_mem
  have d2 := H.entire 0 h0 j hj
  have d3 := H.entire 0 h0 (j+2) (by omega)
  have key : Tr j 0 x * Tr (j+2) 0 x * numP ϕ (t * Complex.I) k c j 0 x =
      ((chi z j * chi z (j+2) : ℝ) : ℂ) * denP ϕ (t * Complex.I) k c j 0 x := by
    refine cancel_entire (f := fun x => Tr j 0 x * Tr (j+2) 0 x * numP ϕ (t * Complex.I) k c j 0 x)
      (g := fun x => ((chi z j * chi z (j+2) : ℝ) : ℂ) * denP ϕ (t * Complex.I) k c j 0 x)
      ((d2.mul d3).mul (numP_diff hd j 0)) ((denP_diff hd j 0).const_mul _) (edge_diff hd j 0).continuous
      (H.edge_up hd hz j 0) (fun y => ?_) x
    have h1 := H.vacuum j hj y
    have h2 := H.vacuum (j+2) (by omega) y
    rw [H.reduced 0 h0 j hj] at h1
    rw [H.reduced 0 h0 (j+2) (by omega)] at h2
    have h3 := cancel_BP (ϕ := ϕ) (η := t * Complex.I) (k := k) (c := c) j 0 y
    have h4 : remP ϕ (t * Complex.I) k c 1 0 (y + (j+1:ℕ) * (t * Complex.I)) *
        remP ϕ (t * Complex.I) k c 1 0 (y - (j+1:ℕ) * (t * Complex.I)) =
        (∏ ν, Qs ϕ (t * Complex.I) (k ν) (c ν - y + j * (t * Complex.I)) *
          Qs ϕ (t * Complex.I) (k ν) (c ν - y - j * (t * Complex.I))) *
        ∏ ν, Qs ϕ (t * Complex.I) (k ν) (c ν - y + (j+2:ℕ) * (t * Complex.I)) *
          Qs ϕ (t * Complex.I) (k ν) (c ν - y - (j+2:ℕ) * (t * Complex.I)) := by
      unfold remP rem two
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ν _ => ?_
      rw [Nat.add_sub_cancel, Pi.zero_apply, zero_div, add_zero]
      have e1 : (c ν:ℂ) - (y + (j+1:ℕ) * (t * Complex.I)) + t * Complex.I = c ν - y - j * (t * Complex.I) := by push_cast; ring
      have e2 : (c ν:ℂ) - (y + (j+1:ℕ) * (t * Complex.I)) - t * Complex.I = c ν - y - (j+2:ℕ) * (t * Complex.I) := by
        push_cast; ring
      have e3 : (c ν:ℂ) - (y - (j+1:ℕ) * (t * Complex.I)) + t * Complex.I = c ν - y + (j+2:ℕ) * (t * Complex.I) := by
        push_cast; ring
      have e4 : (c ν:ℂ) - (y - (j+1:ℕ) * (t * Complex.I)) - t * Complex.I = c ν - y + j * (t * Complex.I) := by push_cast; ring
      rw [e1, e2, e3, e4]
      ring
    rw [Complex.ofReal_mul]
    generalize remP ϕ (t * Complex.I) k c 1 0 (y + (j+1:ℕ) * (t * Complex.I)) *
      remP ϕ (t * Complex.I) k c 1 0 (y - (j+1:ℕ) * (t * Complex.I)) = P at h3 h4 ⊢
    rw [h4] at h3 ⊢
    linear_combination -(Tr j 0 y * Tr (j+2) 0 y) * h3 +
      denP ϕ (t * Complex.I) k c j 0 y * (Tr (j+2) 0 y * remP ϕ (t * Complex.I) k c (j+2) 0 y) * h1 +
      denP ϕ (t * Complex.I) k c j 0 y * (chi z j * ∏ ν, Qs ϕ (t * Complex.I) (k ν) (c ν - y + j * (t * Complex.I)) *
          Qs ϕ (t * Complex.I) (k ν) (c ν - y - j * (t * Complex.I))) * h2
  unfold el
  rw [prod_facB, ← mul_assoc, key, mul_assoc, mul_inv_cancel₀ h, mul_one]

/-- Λ = 2 cosh(z/2) at zero displacement, for pairs of dimension at least 2. -/
theorem Lam_zero (hk : ∀ ν, 1 ≤ k ν) (ht : 0 < t) : LamV ϕ (t * Complex.I) k c Tr 0 = ((2 * Real.cosh (z/2) : ℝ) : ℂ) := by
  have h1 : ∀ ν, resid ϕ (t * Complex.I) (k ν + 1) 2 ((c ν:ℂ) - 0) =
      ϕ (c ν + (k ν + 1 : ℕ) * (t * Complex.I)) * ϕ (c ν - (k ν + 1 : ℕ) * (t * Complex.I)) := fun ν => by
    have := hk ν
    unfold resid
    rw [show min (k ν + 1) 2 - 1 = 1 by omega, Finset.Icc_self, Finset.prod_singleton, sub_zero]
    congr 2 <;> · push_cast; ring
  have h2 : ∏ ν, resid ϕ (t * Complex.I) (k ν + 1) 2 ((c ν:ℂ) - 0) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun ν _ => resid_ne ht hz _ _ (by simpa using ht.le)
  unfold LamV
  rw [H.residual hd hz (by omega), Finset.prod_congr rfl fun ν _ => (h1 ν).symm, mul_div_assoc, div_self h2, mul_one,
    Model.chi_two]

end FusionData

/-! ### The logarithmic differences -/

/-- G_D = δ log 𝒯̃_D. -/
def GD (Tr : ℕ → (ι → ℂ) → ℂ → ℂ) (D : ℕ) (lam : ι → ℂ) (x : ℂ) : ℂ := Complex.log (Tr D lam x / Tr D 0 x)

/-- δl_j = l_j - l_j^0 with the initial value l_j^0 = log(χ_j χ_{j+2}). -/
def dl (ϕ : ℂ → ℂ) (η : ℂ) (k : ι → ℕ) (c : ι → ℝ) (z : ℝ) (Tr : ℕ → (ι → ℂ) → ℂ → ℂ) (j : ℕ) (lam : ι → ℂ) (x : ℂ) : ℂ :=
  Complex.log (el ϕ η k c Tr j lam x) - (lref z j : ℝ)

/-- δh_j = h_j - h_j^0 with h_j = log(1 + e^{l_j}) and the initial value h_j^0 = log(1 + χ_j χ_{j+2}). -/
def dh (ϕ : ℂ → ℂ) (η : ℂ) (k : ι → ℕ) (c : ι → ℝ) (z : ℝ) (Tr : ℕ → (ι → ℂ) → ℂ → ℂ) (j : ℕ) (lam : ι → ℂ) (x : ℂ) : ℂ :=
  Complex.log (1 + el ϕ η k c Tr j lam x) - (soft (lref z j) : ℝ)

/-- R_j, the contribution to δh_j of the factors removed in (3.22): a sum over the pairs. -/
def RP (ϕ : ℂ → ℂ) (η : ℂ) (k : ι → ℕ) (c : ι → ℝ) (j : ℕ) (lam : ι → ℂ) (x : ℂ) : ℂ := ∑ ν, Rj ϕ η j (k ν) (c ν - x) (lam ν)

/-- B_j, the contribution to δl_j of the factors removed in (3.22): a sum over the pairs. -/
def BP (ϕ : ℂ → ℂ) (η : ℂ) (k : ι → ℕ) (c : ι → ℝ) (j : ℕ) (lam : ι → ℂ) (x : ℂ) : ℂ := ∑ ν, Bj ϕ η j (k ν) (c ν - x) (lam ν)

/-- Displacements for which the logarithms of the scalar factors have total modulus at most one, for every row and every real
rapidity. -/
structure SmallLam (ϕ : ℂ → ℂ) (t : ℝ) (k : ι → ℕ) (lam : ι → ℂ) : Prop where
  im : ∀ ν, |(lam ν).im| < 2 * t
  R : ∀ ν (j : ℕ) (x : ℝ), LogLe (facR ϕ (t * Complex.I) j (k ν) x (lam ν) / facR ϕ (t * Complex.I) j (k ν) x 0)
    (1 / (Fintype.card ι + 1))
  B : ∀ ν (j : ℕ) (x : ℝ), LogLe (facB ϕ (t * Complex.I) j (k ν) x (lam ν) / facB ϕ (t * Complex.I) j (k ν) x 0)
    (1 / (Fintype.card ι + 1))

theorem smallLam {t : ℝ} (ht : 0 < t) (hs : Small ϕ t) (k : ι → ℕ) : ∀ᶠ lam in 𝓝 (0 : ι → ℂ), SmallLam ϕ t k lam := by
  have h : ∀ ν, ∀ᶠ lam in 𝓝 (0 : ι → ℂ), |(lam ν).im| < 2 * t ∧ ∀ (j : ℕ) (x : ℝ),
      LogLe (facR ϕ (t * Complex.I) j (k ν) x (lam ν) / facR ϕ (t * Complex.I) j (k ν) x 0) (1 / (Fintype.card ι + 1)) ∧
      LogLe (facB ϕ (t * Complex.I) j (k ν) x (lam ν) / facB ϕ (t * Complex.I) j (k ν) x 0) (1 / (Fintype.card ι + 1)) := by
    intro ν
    have h1 := fac_small ht hs (k ν) (ε := 1 / (Fintype.card ι + 1)) (by positivity)
    have hc : Continuous fun l : ℂ => |l.im| := by fun_prop
    have h2 : ∀ᶠ l in 𝓝 (0:ℂ), |l.im| < 2 * t := (hc.tendsto 0).eventually (gt_mem_nhds (by simpa using ht))
    have h3 : Tendsto (fun lam : ι → ℂ => lam ν) (𝓝 0) (𝓝 0) := (continuous_apply ν).tendsto' 0 0 rfl
    exact h3.eventually (h2.and h1)
  filter_upwards [Filter.eventually_all.2 h] with lam hl
  exact ⟨fun ν => (hl ν).1, fun ν j x => ((hl ν).2 j x).1, fun ν j x => ((hl ν).2 j x).2⟩

theorem card_le : (1:ℝ) / (Fintype.card ι + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg (Fintype.card ι) : (0:ℝ) ≤ _)]

theorem sum_log {F F0 : ι → ℂ} (h0 : ∀ ν, F0 ν ≠ 0) (h : ∀ ν, LogLe (F ν / F0 ν) (1 / (Fintype.card ι + 1))) :
    ∏ ν, F ν = (∏ ν, F0 ν) * Complex.exp (∑ ν, Complex.log (F ν / F0 ν)) ∧ ‖∑ ν, Complex.log (F ν / F0 ν)‖ ≤ 1 := by
  constructor
  · rw [Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ν _ => ?_
    rw [(h ν).exp_log, mul_div_cancel₀ _ (h0 ν)]
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ν _ => (h ν).log_le ?_).trans ?_)
    · exact card_le.trans_lt (by linarith [Real.pi_gt_three])
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_le_one (by positivity)]
      linarith

theorem log_shift {r : ℝ} (hr : 0 < r) {S : ℂ} (hS : ‖S‖ < π) :
    Complex.log ((r:ℂ) * Complex.exp S) = (Real.log r : ℝ) + S := by
  rw [Complex.log_ofReal_mul hr (Complex.exp_ne_zero S), LogLe.log_eq hS]

section Real
variable {t : ℝ} {lam : ι → ℂ} (hz : ∀ u : ℂ, u.im ≠ 0 → ϕ u ≠ 0) (hS : SmallLam ϕ t k lam)
include hz hS

theorem SmallLam.denP_ne (j : ℕ) (x : ℝ) : denP ϕ (t * Complex.I) k c j lam x ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun ν _ => by
    have h := den_ne hz j (k ν) (c ν - x) (hS.im ν)
    rwa [Complex.ofReal_sub] at h

omit hS in
theorem denP_zero_ne (ht : 0 < t) (j : ℕ) (x : ℝ) : denP ϕ (t * Complex.I) k c j 0 x ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun ν _ => by
    have h := den_ne hz j (k ν) (c ν - x) (lam := 0) (by simpa using ht)
    rwa [Complex.ofReal_sub] at h

theorem SmallLam.sum_R (ht : 0 < t) (j : ℕ) (x : ℝ) :
    ∏ ν, facR ϕ (t * Complex.I) j (k ν) (c ν - x) (lam ν) = (∏ ν, facR ϕ (t * Complex.I) j (k ν) (c ν - x) ((0 : ι → ℂ) ν)) *
      Complex.exp (RP ϕ (t * Complex.I) k c j lam x) ∧ ‖RP ϕ (t * Complex.I) k c j lam x‖ ≤ 1 := by
  refine sum_log (F := fun ν => facR ϕ (t * Complex.I) j (k ν) (c ν - x) (lam ν))
    (F0 := fun ν => facR ϕ (t * Complex.I) j (k ν) (c ν - x) 0) (fun ν => ?_) fun ν => ?_
  · have h := den_ne hz j (k ν) (c ν - x) (lam := 0) (by simpa using ht)
    rw [Complex.ofReal_sub] at h
    exact inv_ne_zero h
  · have h := hS.R ν j (c ν - x)
    rwa [Complex.ofReal_sub] at h

theorem SmallLam.sum_B (ht : 0 < t) (j : ℕ) (x : ℝ) :
    ∏ ν, facB ϕ (t * Complex.I) j (k ν) (c ν - x) (lam ν) = (∏ ν, facB ϕ (t * Complex.I) j (k ν) (c ν - x) ((0 : ι → ℂ) ν)) *
      Complex.exp (BP ϕ (t * Complex.I) k c j lam x) ∧ ‖BP ϕ (t * Complex.I) k c j lam x‖ ≤ 1 := by
  refine sum_log (F := fun ν => facB ϕ (t * Complex.I) j (k ν) (c ν - x) (lam ν))
    (F0 := fun ν => facB ϕ (t * Complex.I) j (k ν) (c ν - x) 0) (fun ν => ?_) fun ν => ?_
  · have h := den_ne hz j (k ν) (c ν - x) (lam := 0) (by simpa using ht)
    have h' := num_ne hz j (k ν) (c ν - x) (lam := 0) (by simpa using ht)
    rw [Complex.ofReal_sub] at h h'
    exact mul_ne_zero h' (inv_ne_zero h)
  · have h := hS.B ν j (c ν - x)
    rwa [Complex.ofReal_sub] at h

end Real

theorem fac_cont (hϕ : Continuous ϕ) (j k : ℕ) (lam : ℂ) : Continuous fun w => den ϕ η j k w lam := by
  unfold den two Qs; fun_prop

theorem num_cont (hϕ : Continuous ϕ) (j k : ℕ) (lam : ℂ) : Continuous fun w => num ϕ η j k w lam := by
  unfold num two; split_ifs <;> fun_prop

theorem SmallLam.RP_cont {t : ℝ} {lam : ι → ℂ} (hz : ∀ u : ℂ, u.im ≠ 0 → ϕ u ≠ 0) (hS : SmallLam ϕ t k lam) (ht : 0 < t)
    (hϕ : Continuous ϕ) (j : ℕ) : Continuous fun x : ℝ => RP ϕ (t * Complex.I) k c j lam x := by
  unfold RP
  refine continuous_finsetSum _ fun ν _ => ?_
  have hd : ∀ {l : ℂ}, |l.im| < 2 * t → Continuous fun x : ℝ => facR ϕ (t * Complex.I) j (k ν) ((c ν - x : ℝ) : ℂ) l := fun hl =>
    ((fac_cont hϕ j (k ν) _).comp (by fun_prop)).inv₀ fun x => den_ne hz j (k ν) (c ν - x) hl
  have h0 : ∀ x : ℝ, facR ϕ (t * Complex.I) j (k ν) ((c ν - x : ℝ) : ℂ) 0 ≠ 0 := fun x =>
    inv_ne_zero (den_ne hz j (k ν) (c ν - x) (by simpa using ht))
  have h := ((hd (hS.im ν)).div (hd (l := 0) (by simpa using ht)) h0).clog fun x => (hS.R ν j (c ν - x)).slit card_le
  refine h.congr fun x => ?_
  unfold Rj
  rw [← Complex.ofReal_sub]
  rfl

namespace FusionData
variable {t z : ℝ} {U : Set (ι → ℂ)} {T Tr : ℕ → (ι → ℂ) → ℂ → ℂ} (H : FusionData ϕ t z k c U T Tr)
  (hd : Differentiable ℂ ϕ) (hz : ∀ u : ℂ, u.im ≠ 0 → ϕ u ≠ 0) (ht : 0 < t) {lam : ι → ℂ} (hl : lam ∈ U)
include H hl

theorem ratio {D : ℕ} (hD : 1 ≤ D) {y : ℂ} (hy : |y.im| ≤ t) : LogLe (Tr D lam y / Tr D 0 y) (3/4) := by
  have h := LogLe.of_near (H.near lam hl D hD y hy) le_rfl
  exact h.mono (by norm_num)

theorem GD_le {D : ℕ} (hD : 1 ≤ D) {y : ℂ} (hy : |y.im| ≤ t) : ‖GD Tr D lam y‖ ≤ 3/4 :=
  (H.ratio hl hD hy).log_le (by linarith [Real.pi_gt_three])

include hd hz ht

theorem Tr_exp {D : ℕ} (hD : 1 ≤ D) {y : ℂ} (hy : |y.im| ≤ t) : Tr D lam y = Tr D 0 y * Complex.exp (GD Tr D lam y) := by
  unfold GD
  rw [(H.ratio hl hD hy).exp_log, mul_div_cancel₀ _ (H.Tr_ne hd hz ht hD hy)]

/-- G_D is holomorphic at every point of the closed strip |Im y| ≤ t. -/
theorem GD_diff {D : ℕ} (hD : 1 ≤ D) {y : ℂ} (hy : |y.im| ≤ t) : DifferentiableAt ℂ (GD Tr D lam) y :=
  (((H.entire lam hl D hD) y).div ((H.entire 0 H.zero_mem D hD) y) (H.Tr_ne hd hz ht hD hy)).clog
    ((H.ratio hl hD hy).slit (by norm_num))

theorem GD_one (y : ℂ) : GD Tr 1 lam y = 0 := by
  unfold GD
  rw [H.Tr_one hd hz hl, H.Tr_one hd hz H.zero_mem, div_one, Complex.log_one]

/-- The two logarithmic relations of a row at a real rapidity: δh_j = G_{j+1}(x + η) + G_{j+1}(x - η) + R_j and
δl_j = G_j + G_{j+2} + B_j. -/
theorem edges (hS : SmallLam ϕ t k lam) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    dh ϕ (t * Complex.I) k c z Tr j lam x =
      GD Tr (j+1) lam (x + t * Complex.I) + GD Tr (j+1) lam (x - t * Complex.I) + RP ϕ (t * Complex.I) k c j lam x ∧
    dl ϕ (t * Complex.I) k c z Tr j lam x = GD Tr j lam x + GD Tr (j+2) lam x + BP ϕ (t * Complex.I) k c j lam x := by
  have hπ := Real.pi_gt_three
  have y0 : |(x:ℂ).im| ≤ t := by simpa using ht.le
  have y1 : |((x:ℂ) + t * Complex.I).im| ≤ t := by simp [abs_of_pos ht]
  have y2 : |((x:ℂ) - t * Complex.I).im| ≤ t := by simp [abs_of_pos ht]
  have hj1 : 1 ≤ j + 1 := by omega
  have hj2 : 1 ≤ j + 2 := by omega
  have hn := hS.denP_ne (c := c) hz j x
  have hn0 := denP_zero_ne (k := k) (c := c) hz ht j x
  obtain ⟨r1, r2⟩ := hS.sum_R (c := c) hz ht j x
  obtain ⟨b1, b2⟩ := hS.sum_B (c := c) hz ht j x
  have c1 := chi_pos z hj
  have c2 := chi_pos z hj1
  have c3 := chi_pos z hj2
  constructor
  · have e1 : 1 + el ϕ (t * Complex.I) k c Tr j lam x = (1 + el ϕ (t * Complex.I) k c Tr j 0 x) * Complex.exp
        (GD Tr (j+1) lam (x + t * Complex.I) + GD Tr (j+1) lam (x - t * Complex.I) + RP ϕ (t * Complex.I) k c j lam x) := by
      rw [H.one_add_el hd hz hl hj hn, H.one_add_el hd hz H.zero_mem hj hn0, H.Tr_exp hd hz ht hl hj1 y1,
        H.Tr_exp hd hz ht hl hj1 y2, r1, Complex.exp_add, Complex.exp_add]
      ring
    have e2 : 1 + el ϕ (t * Complex.I) k c Tr j 0 x = ((chi z (j+1) ^ 2 : ℝ) : ℂ) := by
      rw [H.el_zero hd hz hj hn0, ← one_add_chi]; push_cast; ring
    have hb : ‖GD Tr (j+1) lam (x + t * Complex.I) + GD Tr (j+1) lam (x - t * Complex.I) +
        RP ϕ (t * Complex.I) k c j lam x‖ < π := by
      have := norm_add₃_le (a := GD Tr (j+1) lam (x + t * Complex.I)) (b := GD Tr (j+1) lam (x - t * Complex.I))
        (c := RP ϕ (t * Complex.I) k c j lam x)
      linarith [H.GD_le hl hj1 y1, H.GD_le hl hj1 y2]
    unfold dh
    rw [e1, e2, log_shift (by positivity) hb, soft_lref z hj, Real.log_pow]
    push_cast; ring
  · have e1 : el ϕ (t * Complex.I) k c Tr j lam x = el ϕ (t * Complex.I) k c Tr j 0 x * Complex.exp
        (GD Tr j lam x + GD Tr (j+2) lam x + BP ϕ (t * Complex.I) k c j lam x) := by
      unfold el
      rw [H.Tr_exp hd hz ht hl hj y0, H.Tr_exp hd hz ht hl hj2 y0, b1, Complex.exp_add, Complex.exp_add]
      ring
    have hb : ‖GD Tr j lam x + GD Tr (j+2) lam x + BP ϕ (t * Complex.I) k c j lam x‖ < π := by
      have := norm_add₃_le (a := GD Tr j lam x) (b := GD Tr (j+2) lam x) (c := BP ϕ (t * Complex.I) k c j lam x)
      linarith [H.GD_le hl hj y0, H.GD_le hl hj2 y0]
    unfold dl
    rw [e1, H.el_zero hd hz hj hn0, log_shift (mul_pos c1 c3) hb]
    unfold lref
    ring

/-- G_{j+1} = s * (δh_j - R_j) on the line, by the shift formula (3.25). -/
theorem shift (hS : SmallLam ϕ t k lam) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) : GD Tr (j+1) lam x =
    ∫ u : ℝ, (sLine t (x - u) : ℂ) * (dh ϕ (t * Complex.I) k c z Tr j lam u - RP ϕ (t * Complex.I) k c j lam u) := by
  have hj1 : 1 ≤ j + 1 := by omega
  have h := strip_shift (G := GD Tr (j+1) lam) (M := 3/4) ht
    (fun w hw => (H.GD_diff hd hz ht hl hj1 hw).continuousAt.continuousWithinAt)
    (fun w hw => (H.GD_diff hd hz ht hl hj1 (le_of_lt hw)).differentiableWithinAt) (fun w hw => H.GD_le hl hj1 hw) x
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  beta_reduce
  rw [(H.edges hd hz ht hl hS hj u).1, add_sub_cancel_right]

theorem GD_cont {D : ℕ} (hD : 1 ≤ D) {b : ℝ} (hb : |b| ≤ t) : Continuous fun x : ℝ => GD Tr D lam (x + b * Complex.I) := by
  have h : ContinuousOn (GD Tr D lam) {w | |w.im| ≤ t} := fun w hw =>
    (H.GD_diff hd hz ht hl hD hw).continuousAt.continuousWithinAt
  exact h.comp_continuous (by fun_prop) fun x => by simpa using hb

theorem dh_cont (hS : SmallLam ϕ t k lam) {j : ℕ} (hj : 1 ≤ j) :
    Continuous fun x : ℝ => dh ϕ (t * Complex.I) k c z Tr j lam x := by
  have h1 := H.GD_cont hd hz ht hl (D := j+1) (by omega) (b := t) (abs_of_pos ht).le
  have h2 := H.GD_cont hd hz ht hl (D := j+1) (by omega) (b := -t) (by rw [abs_neg, abs_of_pos ht])
  have h3 : Continuous fun x : ℝ => GD Tr (j+1) lam (x + t * Complex.I) + GD Tr (j+1) lam (x + ((-t : ℝ) : ℂ) * Complex.I) +
      RP ϕ (t * Complex.I) k c j lam x := (h1.add h2).add (hS.RP_cont (c := c) hz ht hd.continuous j)
  refine h3.congr fun x => ?_
  rw [(H.edges hd hz ht hl hS hj x).1, show (x:ℂ) + ((-t : ℝ) : ℂ) * Complex.I = x - t * Complex.I by push_cast; ring]

theorem dh_le (hS : SmallLam ϕ t k lam) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    ‖dh ϕ (t * Complex.I) k c z Tr j lam x‖ ≤ 5/2 := by
  have y1 : |((x:ℂ) + t * Complex.I).im| ≤ t := by simp [abs_of_pos ht]
  have y2 : |((x:ℂ) - t * Complex.I).im| ≤ t := by simp [abs_of_pos ht]
  rw [(H.edges hd hz ht hl hS hj x).1]
  have := norm_add₃_le (a := GD Tr (j+1) lam (x + t * Complex.I)) (b := GD Tr (j+1) lam (x - t * Complex.I))
    (c := RP ϕ (t * Complex.I) k c j lam x)
  linarith [H.GD_le hl (D := j+1) (by omega) y1, H.GD_le hl (D := j+1) (by omega) y2, (hS.sum_R (c := c) hz ht j x).2]

omit hd hz ht hl in
/-- δ log Λ = G_2(0). -/
theorem Lam_ratio (hz : ∀ u : ℂ, u.im ≠ 0 → ϕ u ≠ 0) (ht : 0 < t) :
    LamV ϕ (t * Complex.I) k c Tr lam / LamV ϕ (t * Complex.I) k c Tr 0 = Tr 2 lam 0 / Tr 2 0 0 := by
  unfold LamV
  refine div_div_div_cancel_right₀ (Finset.prod_ne_zero_iff.2 fun ν _ => mul_ne_zero (hz _ ?_) (hz _ ?_)) _ _
  · have : ((c ν:ℂ) + (k ν + 1 : ℕ) * (t * Complex.I)).im = (k ν + 1 : ℕ) * t := by simp
    rw [this]; positivity
  · have : ((c ν:ℂ) - (k ν + 1 : ℕ) * (t * Complex.I)).im = -((k ν + 1 : ℕ) * t) := by simp
    rw [this]; exact neg_ne_zero.2 (by positivity)

/-- log Λ = log(2 cosh(z/2)) + G_2(0) for pairs of dimension at least 2. -/
theorem log_Lam (hk : ∀ ν, 1 ≤ k ν) : Complex.log (LamV ϕ (t * Complex.I) k c Tr lam) =
    (Real.log (2 * Real.cosh (z/2)) : ℝ) + GD Tr 2 lam 0 := by
  have y0 : |(0:ℂ).im| ≤ t := by simpa using ht.le
  have h0 := H.Lam_zero hd hz hk ht
  have hc : 0 < 2 * Real.cosh (z/2) := by positivity
  have h1 : LamV ϕ (t * Complex.I) k c Tr 0 ≠ 0 := by rw [h0]; exact Complex.ofReal_ne_zero.2 hc.ne'
  have h2 := H.Lam_ratio hz ht (lam := lam)
  rw [H.Tr_exp hd hz ht hl (D := 2) (by omega) y0, mul_div_cancel_left₀ _ (H.Tr_ne hd hz ht (by omega) y0), div_eq_iff h1, h0,
    mul_comm (Complex.exp _)] at h2
  rw [h2, log_shift hc ((H.GD_le hl (by omega) y0).trans_lt (by linarith [Real.pi_gt_three]))]

end FusionData

end Pairs

/-! ### The operator 𝒦 on complex functions and the relations (4.12) -/

section Operator
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- The operator 𝒦 of Section 4.1 on complex functions: (𝒦h)_j = s * (h_{j-1} + h_{j+1}) with h_0 = 0. -/
def KOpC (μ : Measure X) (s : X → ℝ) (h : ℕ → X → ℂ) (j : ℕ) (x : X) : ℂ :=
  convolution s (fun y => (if j = 1 then 0 else h (j-1) y) + h (j+1) y) (ContinuousLinearMap.lsmul ℝ ℝ) μ x

theorem KOpC_eq (S : HalfKernel X μ) (h : ℕ → X → ℂ) (j : ℕ) (x : X) :
    KOpC μ S.s h j x = S.cv (fun y => (if j = 1 then 0 else h (j-1) y) + h (j+1) y) x := by
  unfold KOpC
  rw [convolution_lsmul, S.cv_eq]

/-- On real functions it is the operator of Section 4.1. -/
theorem KOpC_ofReal (S : HalfKernel X μ) (h : ℕ → X → ℝ) (j : ℕ) (x : X) :
    KOpC μ S.s (fun i y => (h i y : ℂ)) j x = (KOp μ S.s h j x : ℝ) := by
  rw [KOpC_eq]
  unfold KOp
  rw [← S.cv_eq_convolution]
  unfold HalfKernel.cv
  rw [← integral_complex_ofReal]
  congr 1
  funext y
  split_ifs <;> push_cast <;> rfl

/-- The relations (4.12) on the rapidity space X with the kernel s: G_{j+1} = s * (δh_j - R_j), G_1 = 0,
δl_j = G_j + G_{j+2} + B_j, δl = 𝒦δh + B - 𝒦R and δ log Λ = (s * (δh_1 - R_1))(0). -/
structure Elim (M : Model X μ) (G δh δl R B : ℕ → X → ℂ) (δΛ : ℂ) : Prop where
  shift : ∀ j, 1 ≤ j → ∀ x, G (j+1) x = M.S.cv (fun y => δh j y - R j y) x
  one : ∀ x, G 1 x = 0
  level : ∀ j, 1 ≤ j → ∀ x, δl j x = G j x + G (j+2) x + B j x
  elim : ∀ j, 1 ≤ j → ∀ x, δl j x = KOpC μ M.S.s δh j x + B j x - KOpC μ M.S.s R j x
  value : δΛ = M.S.cv (fun y => δh 1 y - R 1 y) 0

theorem Elim.of_rows (M : Model X μ) {G δh δl R B : ℕ → X → ℂ} {δΛ : ℂ} (hh : ∀ j, 1 ≤ j → BM (δh j)) (hR : ∀ j, 1 ≤ j → BM (R j))
    (shift : ∀ j, 1 ≤ j → ∀ x, G (j+1) x = M.S.cv (fun y => δh j y - R j y) x) (one : ∀ x, G 1 x = 0)
    (level : ∀ j, 1 ≤ j → ∀ x, δl j x = G j x + G (j+2) x + B j x) (value : δΛ = G 2 0) : Elim M G δh δl R B δΛ := by
  refine ⟨shift, one, level, fun j hj x => ?_, value.trans (shift 1 le_rfl 0)⟩
  have hs : ∀ i, 1 ≤ i → M.S.cv (fun y => δh i y - R i y) x = M.S.cv (δh i) x - M.S.cv (R i) x := fun i hi =>
    integral_sub ((HalfKernel.bm_sub_left (hh i hi) x).integrable _) ((HalfKernel.bm_sub_left (hR i hi) x).integrable _)
  have ha : ∀ {h : ℕ → X → ℂ}, (∀ i, 1 ≤ i → BM (h i)) → ∀ i, 1 ≤ i → ∀ i', 1 ≤ i' →
      M.S.cv (fun y => h i y + h i' y) x = M.S.cv (h i) x + M.S.cv (h i') x := fun hb i hi i' hi' =>
    integral_add ((HalfKernel.bm_sub_left (hb i hi) x).integrable _) ((HalfKernel.bm_sub_left (hb i' hi') x).integrable _)
  rw [level j hj, KOpC_eq, KOpC_eq, shift (j+1) (by omega), hs (j+1) (by omega)]
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  cases n with
  | zero =>
    simp only [zero_add, ite_true, one]
    ring
  | succ n =>
    have e : ¬ (n + 1 + 1 = 1) := by omega
    simp only [e, ite_false, Nat.add_sub_cancel]
    rw [shift (n+1) (by omega), hs (n+1) (by omega), ha hh (n+1) (by omega) (n+1+1+1) (by omega),
      ha hR (n+1) (by omega) (n+1+1+1) (by omega)]
    ring

end Operator

section Line
variable {ι : Type*} [Fintype ι] {k : ι → ℕ} {c : ι → ℝ} {z : ℝ} {U : Set (ι → ℂ)} {T Tr : ℕ → (ι → ℂ) → ℂ → ℂ}

/-- **(4.12) at Δ = 1**, on the line with s(x) = 1/(4 cosh(πx/2)): for all sufficiently small displacements of finitely many
pairs, G_D = s * (δh_j - R_j) with D = j + 1, G_1 = 0, δl_j = G_{D-1} + G_{D+1} + B_j, δl = 𝒦δh + B - 𝒦R and
δ log Λ = (s * (δh_1 - R_1))(0). -/
theorem elimination_isotropic (H : FusionData phiR 1 z k c U T Tr) : ∀ᶠ lam in 𝓝 (0 : ι → ℂ),
    Elim lineModel (fun D x => GD Tr D lam x) (fun j x => dh phiR Complex.I k c z Tr j lam x)
      (fun j x => dl phiR Complex.I k c z Tr j lam x) (fun j x => RP phiR Complex.I k c j lam x)
      (fun j x => BP phiR Complex.I k c j lam x)
      (Complex.log (LamV phiR Complex.I k c Tr lam / LamV phiR Complex.I k c Tr 0)) := by
  filter_upwards [H.nhds, smallLam one_pos (small_R one_pos) k] with lam hl hS
  have e : ((1:ℝ):ℂ) * Complex.I = Complex.I := by simp
  have h1 := fun j (hj : 1 ≤ j) x => H.shift phiR_diff phiR_im one_pos hl hS hj x
  have h2 := fun j (hj : 1 ≤ j) x => H.edges phiR_diff phiR_im one_pos hl hS hj x
  have h3 := fun j (hj : 1 ≤ j) => H.dh_cont phiR_diff phiR_im one_pos hl hS hj
  have h4 := fun j (hj : 1 ≤ j) x => H.dh_le phiR_diff phiR_im one_pos hl hS hj x
  have h5 := fun j => hS.RP_cont (c := c) phiR_im one_pos phiR_diff.continuous j
  have h6 := fun j x => (hS.sum_R (c := c) phiR_im one_pos j x).2
  have h7 := H.Lam_ratio phiR_im one_pos (lam := lam)
  simp only [e] at h1 h2 h3 h4 h5 h6 h7
  refine Elim.of_rows lineModel (fun j hj => ⟨(h3 j hj).measurable, _, h4 j hj⟩) (fun j _ => ⟨(h5 j).measurable, _, h6 j⟩)
    (fun j hj x => ?_) (fun x => H.GD_one phiR_diff phiR_im one_pos hl x) (fun j hj x => (h2 j hj x).2) ?_
  · rw [h1 j hj x, HalfKernel.cv_swap]; rfl
  · rw [h7, Complex.ofReal_zero]; rfl

end Line

/-! ### The circle -/

/-- A 2π-periodic function on the line as a function on the circle. -/
def onCirc (f : ℝ → ℂ) (v : Circ) : ℂ := f (Quotient.out v)

theorem onCirc_lift {f : ℝ → ℂ} (h : Function.Periodic f (2 * π)) (v : Circ) : onCirc f v = h.lift v := by
  have h1 : ((Quotient.out v : ℝ) : Circ) = v := Quotient.out_eq' v
  conv_rhs => rw [← h1]
  exact (h.lift_coe _).symm

theorem onCirc_coe {f : ℝ → ℂ} (h : Function.Periodic f (2 * π)) (x : ℝ) : onCirc f (x : Circ) = f x :=
  (onCirc_lift h _).trans (h.lift_coe x)

theorem onCirc_cont {f : ℝ → ℂ} (h : Function.Periodic f (2 * π)) (hf : Continuous f) : Continuous (onCirc f) := by
  rw [funext (onCirc_lift h)]
  exact Continuous.quotient_lift (s := QuotientAddGroup.leftRel (AddSubgroup.zmultiples (2*π))) hf _

theorem phiT_per (u : ℂ) : phiT (u - 2 * π) = -phiT u := by
  unfold phiT
  rw [sub_div, mul_div_cancel_left₀ _ (two_ne_zero' ℂ), Complex.sin_sub_pi]

section Period
variable (hϕ : ∀ u, ϕ (u - 2 * π) = -ϕ u)
include hϕ

theorem Qs_per (l : ℕ) (u : ℂ) : Qs ϕ η l (u - 2 * π) = (-1) ^ l * Qs ϕ η l u := by
  unfold Qs
  rw [← Finset.card_range l, ← Finset.prod_const, Finset.card_range, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show u - 2 * π + ((l:ℂ) - 1 - 2 * (i:ℂ)) * η = u + ((l:ℂ) - 1 - 2 * (i:ℂ)) * η - 2 * π by ring, hϕ]
  ring

omit hϕ in
theorem two_per {f : ℂ → ℂ} {e : ℂ} (he : e * e = 1) (hf : ∀ u, f (u - 2 * π) = e * f u) (w lam : ℂ) :
    two η f (w - 2 * π) lam = two η f w lam := by
  unfold two
  rw [show w - 2 * π + (η + lam/2) = w + (η + lam/2) - 2 * π by ring,
    show w - 2 * π - (η + lam/2) = w - (η + lam/2) - 2 * π by ring, hf, hf]
  linear_combination (f (w + (η + lam/2)) * f (w - (η + lam/2))) * he

omit hϕ in
theorem sign_sq (l : ℕ) : (-1:ℂ) ^ l * (-1) ^ l = 1 := by rw [← mul_pow]; norm_num

theorem rem_per (d D : ℕ) (w lam : ℂ) : rem ϕ η d D (w - 2 * π) lam = rem ϕ η d D w lam :=
  two_per (sign_sq _) (Qs_per hϕ _) w lam

theorem den_per (j k : ℕ) (w lam : ℂ) : den ϕ η j k (w - 2 * π) lam = den ϕ η j k w lam := by
  refine two_per (e := 1) (one_mul 1) (fun u => ?_) w lam
  rw [show u - 2 * π + ((max j k + 1 : ℕ) : ℂ) * η = u + ((max j k + 1 : ℕ) : ℂ) * η - 2 * π by ring,
    show u - 2 * π - ((max j k + 1 : ℕ) : ℂ) * η = u - ((max j k + 1 : ℕ) : ℂ) * η - 2 * π by ring, Qs_per hϕ, Qs_per hϕ]
  linear_combination (Qs ϕ η (min j k) (u + ((max j k + 1 : ℕ) : ℂ) * η) * Qs ϕ η (min j k) (u - ((max j k + 1 : ℕ) : ℂ) * η)) *
    sign_sq (min j k)

theorem num_per (j k : ℕ) (w lam : ℂ) : num ϕ η j k (w - 2 * π) lam = num ϕ η j k w lam := by
  unfold num
  split_ifs
  · exact two_per (e := -1) (by norm_num) (fun u => by rw [hϕ]; ring) w lam
  · rfl

variable {ι : Type*} [Fintype ι] {k : ι → ℕ} {c : ι → ℝ}

theorem remP_per (D : ℕ) (lam : ι → ℂ) (y : ℂ) : remP ϕ η k c D lam (y + 2 * π) = remP ϕ η k c D lam y := by
  unfold remP
  refine Finset.prod_congr rfl fun ν _ => ?_
  rw [← sub_sub, rem_per hϕ]

theorem RP_per (j : ℕ) (lam : ι → ℂ) (y : ℂ) : RP ϕ η k c j lam (y + 2 * π) = RP ϕ η k c j lam y := by
  unfold RP Rj facR
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← sub_sub, den_per hϕ, den_per hϕ]

theorem BP_per (j : ℕ) (lam : ι → ℂ) (y : ℂ) : BP ϕ η k c j lam (y + 2 * π) = BP ϕ η k c j lam y := by
  unfold BP Bj facB
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← sub_sub, den_per hϕ, den_per hϕ, num_per hϕ, num_per hϕ]

/-- The reduced eigenvalues inherit the period 2π of the transfer eigenvalues. -/
theorem FusionData.Tr_per {t z : ℝ} {U : Set (ι → ℂ)} {T Tr : ℕ → (ι → ℂ) → ℂ → ℂ} (H : FusionData ϕ t z k c U T Tr)
    (hd : Differentiable ℂ ϕ) (hz : ∀ u : ℂ, u.im ≠ 0 → ϕ u ≠ 0)
    (hp : ∀ lam ∈ U, ∀ D, 1 ≤ D → ∀ y, T D lam (y + 2 * π) = T D lam y) {lam : ι → ℂ} (hl : lam ∈ U) {D : ℕ} (hD : 1 ≤ D)
    (y : ℂ) :
    Tr D lam (y + 2 * π) = Tr D lam y := by
  refine cancel_entire (f := fun y => Tr D lam (y + 2 * π)) (g := Tr D lam) (P := remP ϕ (t * Complex.I) k c D lam)
    ((H.entire lam hl D hD).comp (differentiable_id.add_const _)) (H.entire lam hl D hD) (remP_diff hd D lam).continuous
    (by simpa using remP_up (t := t) (k := k) (c := c) hz D lam 0) (fun y => ?_) y
  rw [← H.reduced lam hl D hD, ← hp lam hl D hD y, H.reduced lam hl D hD, remP_per hϕ]

theorem FusionData.GD_per {t z : ℝ} {U : Set (ι → ℂ)} {T Tr : ℕ → (ι → ℂ) → ℂ → ℂ} (H : FusionData ϕ t z k c U T Tr)
    (hd : Differentiable ℂ ϕ) (hz : ∀ u : ℂ, u.im ≠ 0 → ϕ u ≠ 0)
    (hp : ∀ lam ∈ U, ∀ D, 1 ≤ D → ∀ y, T D lam (y + 2 * π) = T D lam y) {lam : ι → ℂ} (hl : lam ∈ U) {D : ℕ} (hD : 1 ≤ D)
    (y : ℂ) :
    GD Tr D lam (y + 2 * π) = GD Tr D lam y := by
  unfold GD
  rw [H.Tr_per hϕ hd hz hp hl hD, H.Tr_per hϕ hd hz hp H.zero_mem hD]

theorem FusionData.el_per {t z : ℝ} {U : Set (ι → ℂ)} {T Tr : ℕ → (ι → ℂ) → ℂ → ℂ} (H : FusionData ϕ t z k c U T Tr)
    (hd : Differentiable ℂ ϕ) (hz : ∀ u : ℂ, u.im ≠ 0 → ϕ u ≠ 0)
    (hp : ∀ lam ∈ U, ∀ D, 1 ≤ D → ∀ y, T D lam (y + 2 * π) = T D lam y) {lam : ι → ℂ} (hl : lam ∈ U) {j : ℕ} (hj : 1 ≤ j)
    (y : ℂ) :
    el ϕ η k c Tr j lam (y + 2 * π) = el ϕ η k c Tr j lam y := by
  unfold el facB
  rw [H.Tr_per hϕ hd hz hp hl hj, H.Tr_per hϕ hd hz hp hl (D := j+2) (by omega)]
  refine congrArg (fun P => Tr j lam y * Tr (j+2) lam y * P) (Finset.prod_congr rfl fun ν _ => ?_)
  rw [← sub_sub, num_per hϕ, den_per hϕ]

end Period

theorem per_real {F : ℂ → ℂ} (h : ∀ y, F (y + 2 * π) = F y) : Function.Periodic (fun x : ℝ => F x) (2 * π) := fun x => by
  beta_reduce
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  exact h x

/-- The convolution with s on the circle of a periodic function is the convolution on the line. -/
theorem onCirc_cv {t : ℝ} (ht : 0 < t) {g f : ℝ → ℂ} (pg : Function.Periodic g (2 * π)) (pf : Function.Periodic f (2 * π))
    (cf : Continuous f) (h : ∀ x : ℝ, g x = ∫ u : ℝ, (sLine t (x - u) : ℂ) * f u) (v : Circ) :
    onCirc g v = (circHalf t ht).cv (onCirc f) v := by
  induction v using QuotientAddGroup.induction_on with
  | H x =>
    have hu := circ_unfold (integrable_sLine ht) (continuous_sCirc ht) (onCirc_cont pf cf) x
    rw [onCirc_coe pg, h x, HalfKernel.cv_swap]
    refine Eq.trans ?_ (hu.symm.trans ?_)
    · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      beta_reduce
      rw [onCirc_coe pf]
    · rfl

section Circle
variable {ι : Type*} [Fintype ι] {k : ι → ℕ} {c : ι → ℝ} {z : ℝ} {U : Set (ι → ℂ)} {T Tr : ℕ → (ι → ℂ) → ℂ → ℂ}

/-- **(4.12) for Δ > 1**, on the circle of length 2π with η = it, t = arcosh Δ and the kernel s of Section 4.1.  The transfer
eigenvalues have the period 2π in y, so all functions are functions on the circle. -/
theorem elimination_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) (H : FusionData phiT (Real.arcosh Δ) z k c U T Tr)
    (hp : ∀ lam ∈ U, ∀ D, 1 ≤ D → ∀ y, T D lam (y + 2 * π) = T D lam y) : ∀ᶠ lam in 𝓝 (0 : ι → ℂ),
    (∀ j, 1 ≤ j → Function.Periodic (fun x : ℝ => GD Tr j lam x) (2 * π) ∧
      Function.Periodic (fun x : ℝ => dh phiT (Real.arcosh Δ * Complex.I) k c z Tr j lam x) (2 * π) ∧
      Function.Periodic (fun x : ℝ => dl phiT (Real.arcosh Δ * Complex.I) k c z Tr j lam x) (2 * π) ∧
      Function.Periodic (fun x : ℝ => RP phiT (Real.arcosh Δ * Complex.I) k c j lam x) (2 * π) ∧
      Function.Periodic (fun x : ℝ => BP phiT (Real.arcosh Δ * Complex.I) k c j lam x) (2 * π)) ∧
    Elim (circleModel Δ hΔ) (fun D => onCirc fun x => GD Tr D lam x)
      (fun j => onCirc fun x => dh phiT (Real.arcosh Δ * Complex.I) k c z Tr j lam x)
      (fun j => onCirc fun x => dl phiT (Real.arcosh Δ * Complex.I) k c z Tr j lam x)
      (fun j => onCirc fun x => RP phiT (Real.arcosh Δ * Complex.I) k c j lam x)
      (fun j => onCirc fun x => BP phiT (Real.arcosh Δ * Complex.I) k c j lam x)
      (Complex.log (LamV phiT (Real.arcosh Δ * Complex.I) k c Tr lam / LamV phiT (Real.arcosh Δ * Complex.I) k c Tr 0)) := by
  have ht := Real.arcosh_pos hΔ
  filter_upwards [H.nhds, smallLam ht (small_T ht) k] with lam hl hS
  have pG : ∀ j, 1 ≤ j → Function.Periodic (fun x : ℝ => GD Tr j lam x) (2 * π) := fun j hj =>
    per_real (F := GD Tr j lam) (H.GD_per phiT_per phiT_diff phiT_im hp hl hj)
  have pR : ∀ j, Function.Periodic (fun x : ℝ => RP phiT (Real.arcosh Δ * Complex.I) k c j lam x) (2 * π) := fun j =>
    per_real (RP_per phiT_per j lam)
  have pB : ∀ j, Function.Periodic (fun x : ℝ => BP phiT (Real.arcosh Δ * Complex.I) k c j lam x) (2 * π) := fun j =>
    per_real (BP_per phiT_per j lam)
  have pe := fun j (hj : 1 ≤ j) => H.el_per (η := Real.arcosh Δ * Complex.I) phiT_per phiT_diff phiT_im hp hl hj
  have ph : ∀ j, 1 ≤ j → Function.Periodic (fun x : ℝ => dh phiT (Real.arcosh Δ * Complex.I) k c z Tr j lam x) (2 * π) :=
    fun j hj => per_real (F := dh phiT (Real.arcosh Δ * Complex.I) k c z Tr j lam) fun y => by unfold dh; rw [pe j hj]
  have pl : ∀ j, 1 ≤ j → Function.Periodic (fun x : ℝ => dl phiT (Real.arcosh Δ * Complex.I) k c z Tr j lam x) (2 * π) :=
    fun j hj => per_real (F := dl phiT (Real.arcosh Δ * Complex.I) k c z Tr j lam) fun y => by unfold dl; rw [pe j hj]
  refine ⟨fun j hj => ⟨pG j hj, ph j hj, pl j hj, pR j, pB j⟩, ?_⟩
  have ch := fun j (hj : 1 ≤ j) => onCirc_cont (ph j hj) (H.dh_cont phiT_diff phiT_im ht hl hS hj)
  have cR := fun j => onCirc_cont (pR j) (hS.RP_cont (c := c) phiT_im ht phiT_diff.continuous j)
  refine Elim.of_rows (circleModel Δ hΔ) (fun j hj => ⟨(ch j hj).measurable, 5/2, fun v => ?_⟩)
    (fun j _ => ⟨(cR j).measurable, 1, fun v => ?_⟩) (fun j hj v => ?_) (fun v => ?_) (fun j hj v => ?_) ?_
  · exact H.dh_le phiT_diff phiT_im ht hl hS hj _
  · exact (hS.sum_R (c := c) phiT_im ht j _).2
  · exact onCirc_cv ht (pG (j+1) (by omega)) (f := fun x => dh phiT (Real.arcosh Δ * Complex.I) k c z Tr j lam x -
      RP phiT (Real.arcosh Δ * Complex.I) k c j lam x) ((ph j hj).sub (pR j))
      ((H.dh_cont phiT_diff phiT_im ht hl hS hj).sub (hS.RP_cont (c := c) phiT_im ht phiT_diff.continuous j))
      (fun x => H.shift phiT_diff phiT_im ht hl hS hj x) v
  · exact H.GD_one phiT_diff phiT_im ht hl _
  · exact (H.edges phiT_diff phiT_im ht hl hS hj _).2
  · rw [H.Lam_ratio phiT_im ht]
    have h1 := onCirc_coe (pG 2 (by omega)) 0
    rw [Complex.ofReal_zero] at h1
    exact h1.symm

end Circle

/-! ### The first derivatives of R_j and B_j -/

section Sources
variable {ι : Type*} [Fintype ι] {k : ι → ℕ} {c : ι → ℝ}

theorem log_div_self (a : ℂ) : Complex.log (a / a) = 0 := by
  rcases eq_or_ne a 0 with rfl | h
  · simp
  · rw [div_self h, Complex.log_one]

/-- With one displaced pair, R_j and B_j are the terms of this pair. -/
theorem source_single [DecidableEq ι] (j : ℕ) (ν : ι) (τ x : ℂ) :
    RP ϕ η k c j (Pi.single ν τ) x = Rj ϕ η j (k ν) (c ν - x) τ ∧
      BP ϕ η k c j (Pi.single ν τ) x = Bj ϕ η j (k ν) (c ν - x) τ := by
  constructor
  · unfold RP
    rw [Finset.sum_eq_single ν (fun ν' _ h => by rw [Pi.single_eq_of_ne h]; exact log_div_self _) (by simp), Pi.single_eq_same]
  · unfold BP
    rw [Finset.sum_eq_single ν (fun ν' _ h => by rw [Pi.single_eq_of_ne h]; exact log_div_self _) (by simp), Pi.single_eq_same]

/-- The derivatives of the terms R_j, B_j of (4.12) in the displacement of one pair at λ = 0 are iπ r_j and iπ b'_j of (4.13),
at Δ = 1. -/
theorem source_isotropic [DecidableEq ι] (j : ℕ) (ν : ι) (x : ℝ) :
    HasDerivAt (fun τ : ℂ => RP phiR Complex.I k c j (Pi.single ν τ) x)
      (Complex.I * π * (lineModel.srcR (k ν) j (c ν - x) : ℝ)) 0 ∧
    HasDerivAt (fun τ : ℂ => BP phiR Complex.I k c j (Pi.single ν τ) x)
      (Complex.I * π * (lineModel.srcB (k ν) j (c ν - x) : ℝ)) 0 := by
  have h := first_line_isotropic j (k ν) (c ν) x
  rw [Complex.ofReal_sub] at h
  exact ⟨h.1.congr_of_eventuallyEq (Eventually.of_forall fun τ => (source_single j ν τ x).1),
    h.2.congr_of_eventuallyEq (Eventually.of_forall fun τ => (source_single j ν τ x).2)⟩

/-- The same for Δ > 1. -/
theorem source_easyAxis [DecidableEq ι] {Δ : ℝ} (hΔ : 1 < Δ) (j : ℕ) (ν : ι) (x : ℝ) :
    HasDerivAt (fun τ : ℂ => RP phiT (Real.arcosh Δ * Complex.I) k c j (Pi.single ν τ) x)
      (Complex.I * π * ((circleModel Δ hΔ).srcR (k ν) j ((c ν - x : ℝ) : Circ) : ℝ)) 0 ∧
    HasDerivAt (fun τ : ℂ => BP phiT (Real.arcosh Δ * Complex.I) k c j (Pi.single ν τ) x)
      (Complex.I * π * ((circleModel Δ hΔ).srcB (k ν) j ((c ν - x : ℝ) : Circ) : ℝ)) 0 := by
  have h := first_line_easyAxis hΔ j (k ν) (c ν) x
  rw [Complex.ofReal_sub] at h
  exact ⟨h.1.congr_of_eventuallyEq (Eventually.of_forall fun τ => (source_single j ν τ x).1),
    h.2.congr_of_eventuallyEq (Eventually.of_forall fun τ => (source_single j ν τ x).2)⟩

theorem sum_deriv {F : ι → ℂ → ℂ} {a : ℂ} (h : ∀ ν, HasDerivAt (F ν) a 0) (β : ι → ℝ) :
    HasDerivAt (fun s : ℂ => ∑ ν, F ν (s * β ν)) ((∑ ν, β ν : ℝ) * a) 0 := by
  have h1 : ∀ ν ∈ Finset.univ, HasDerivAt (fun s : ℂ => F ν (s * β ν)) (a * β ν) 0 := fun ν _ =>
    (h ν).comp_of_eq 0 (hasDerivAt_mul_const (β ν : ℂ)) (zero_mul _).symm
  refine (HasDerivAt.fun_sum h1).congr_deriv ?_
  rw [← Finset.mul_sum, mul_comm]
  push_cast
  rfl

/-- **The temperature pairs at Δ = 1** (07_thermal.tex:88-92): for pairs of dimension 2 and centre 0 with λ_i = 2igβ_i the parts
of R_j and B_j of first order in β are -2πg b r_j and -2πg b b'_j with k = 1 and b = Σ β_i.  Each term depends on one β_i only,
so there are no other terms when β_i² = 0. -/
theorem thermal_sum_isotropic (β : ι → ℝ) (j : ℕ) (x : ℝ) :
    HasDerivAt (fun s : ℂ => RP phiR Complex.I (fun _ => 1) (fun _ => 0) j (fun ν => 2 * Complex.I * lineModel.g * (s * β ν)) x)
      (thR lineModel (∑ ν, β ν) j x) 0 ∧
    HasDerivAt (fun s : ℂ => BP phiR Complex.I (fun _ => 1) (fun _ => 0) j (fun ν => 2 * Complex.I * lineModel.g * (s * β ν)) x)
      (thB lineModel (∑ ν, β ν) j x) 0 := by
  have h := thermal_isotropic j x
  rw [Complex.ofReal_sub] at h
  refine ⟨(sum_deriv (fun _ => h.1) β).congr_deriv ?_, (sum_deriv (fun _ => h.2) β).congr_deriv ?_⟩
  · unfold thR; push_cast; ring
  · unfold thB; push_cast; ring

/-- The temperature pairs for Δ > 1. -/
theorem thermal_sum_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) (β : ι → ℝ) (j : ℕ) (x : ℝ) :
    HasDerivAt (fun s : ℂ => RP phiT (Real.arcosh Δ * Complex.I) (fun _ => 1) (fun _ => 0) j
      (fun ν => 2 * Complex.I * (circleModel Δ hΔ).g * (s * β ν)) x) (thR (circleModel Δ hΔ) (∑ ν, β ν) j (x : Circ)) 0 ∧
    HasDerivAt (fun s : ℂ => BP phiT (Real.arcosh Δ * Complex.I) (fun _ => 1) (fun _ => 0) j
      (fun ν => 2 * Complex.I * (circleModel Δ hΔ).g * (s * β ν)) x) (thB (circleModel Δ hΔ) (∑ ν, β ν) j (x : Circ)) 0 := by
  have h := thermal_easyAxis hΔ j x
  rw [Complex.ofReal_sub] at h
  refine ⟨(sum_deriv (fun _ => h.1) β).congr_deriv ?_, (sum_deriv (fun _ => h.2) β).congr_deriv ?_⟩
  · unfold thR; push_cast; ring
  · unfold thB; push_cast; ring

end Sources

#print axioms FusionData.residual
#print axioms FusionData.Lam_tendsto
#print axioms FusionData.Lam_zero
#print axioms FusionData.el_tendsto
#print axioms FusionData.one_add_el_quot
#print axioms FusionData.log_Lam
#print axioms elimination_isotropic
#print axioms elimination_easyAxis
#print axioms source_isotropic
#print axioms source_easyAxis
#print axioms thermal_sum_isotropic
#print axioms thermal_sum_easyAxis
end XXZ.AnnalsGibbs.TBA.Column
end
