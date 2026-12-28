import Bridge.CluStep

/-!
Exponential decay of correlations in open chains of links.

`step` is the induction step for the estimate `Dec` of `CluStep`: from all distances smaller than l to the distance l.  With
constants r, ρ, D that depend only on the bound J for the norms of the links, `Dec` follows for all distances and all chains
(`dec_all`), and then |⟨XY⟩ - ⟨X⟩⟨Y⟩| ≤ 6Dρ^{q-p}‖X‖‖Y‖ for X on the sites < p and Y on the sites ≥ q (`clustering`).
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace XXZ.AnnalsGibbs.TBA.Bridge.Clu
open Step61.Site.Fusion.Spin.Pass Product Gibbs Gibbs.Bond Gibbs.Centered
variable {N : ℕ} {J : ℝ} {h : ℕ → Physical N}

/-- The constant T of `Dec`. -/
def capT (J : ℝ) : ℝ := 8 * size J ^ 4

/-- The part of the mean that is removed in one step. -/
def gain (J : ℝ) : ℝ := 1 / (2 * size J ^ 4)

/-- The constant of the errors in one step. -/
def errC (J : ℝ) : ℝ := 2 * size J ^ 3 * tail J * capT J

theorem size4 (hJ : 0 ≤ J) : 1 ≤ size J ^ 4 := one_le_pow₀ (one_le_size hJ)

theorem capT_ge (hJ : 0 ≤ J) : 3 ≤ capT J := by unfold capT; linarith [size4 hJ]

theorem gain_pos (J : ℝ) : 0 < gain J := by have := size_pos J; unfold gain; positivity

theorem gain_le (hJ : 0 ≤ J) : gain J ≤ 1/2 := by
  unfold gain
  have := size4 hJ
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem errC_nonneg (hJ : 0 ≤ J) : 0 ≤ errC J := by
  have h1 := size_pos J
  have h2 := tail_nonneg hJ
  have h3 := capT_ge hJ
  unfold errC
  positivity

section Step
variable (hh : Links J h) {D ρ : ℝ} {r l a p : ℕ} (hap : a ≤ p) (hN : p + l ≤ N) (hl : 2 * r + 2 ≤ l)
include hh hap hN hl

theorem trans_close (s : ℕ) (hs : p + r + s + 2 ≤ p + l) {X Y : Physical N} {m : ℝ} (hb : ‖X‖ ≤ capT J * m)
    (hY : Supp {k | p + l ≤ k} Y) :
    ‖mean (ham h a N) (X * Y) - mean (ham h (p+r+1) N) (trans h a (p+r) s X * Y)‖ ≤ errC J * (2:ℝ)⁻¹ ^ s * m * ‖Y‖ := by
  have hS := size_pos J
  have ht := tail_nonneg hh.nonneg
  have h1 := trans_approx hh (a := a) (j := p + r) (by omega) (by omega) s (X := X) (hY.right hs)
  refine h1.trans ?_
  calc 2 * size J ^ 3 * tail J * (2:ℝ)⁻¹ ^ s * ‖X‖ * ‖Y‖ ≤ 2 * size J ^ 3 * tail J * (2:ℝ)⁻¹ ^ s * (capT J * m) * ‖Y‖ := by
        gcongr
    _ = _ := by unfold errC; ring

theorem trans_total (s : ℕ) {X : Physical N} {m : ℝ} (hb : ‖X‖ ≤ capT J * m) (hm : mean (ham h a N) X = (m:ℂ)) :
    ‖(m:ℂ) - mean (ham h (p+r+1) N) (trans h a (p+r) s X)‖ ≤ errC J * (2:ℝ)⁻¹ ^ s * m := by
  have hS := size_pos J
  have ht := tail_nonneg hh.nonneg
  have h1 := trans_approx hh (a := a) (j := p + r) (by omega) (by omega) s (X := X) (Supp.one (N := N))
  rw [Matrix.mul_one, Matrix.mul_one, hm, norm_unit, mul_one] at h1
  refine h1.trans ?_
  calc 2 * size J ^ 3 * tail J * (2:ℝ)⁻¹ ^ s * ‖X‖ ≤ 2 * size J ^ 3 * tail J * (2:ℝ)⁻¹ ^ s * (capT J * m) := by gcongr
    _ = _ := by unfold errC; ring

variable (hρ : 3/4 ≤ ρ) (hρ1 : ρ ≤ 1) (hD : 0 ≤ D) (H : ∀ l' < l, Dec h (capT J) D ρ l')
include hρ hρ1 hD H

/-- The covariance hardly changes when the range of the local approximation is enlarged. -/
theorem trans_far {X Y : Physical N} {m : ℝ} (hX : IsSelfAdjoint X) (hXs : Supp {k | k < p} X) (hb : ‖X‖ ≤ capT J * m)
    (hY : Supp {k | p + l ≤ k} Y) (k : ℕ) (hk : 2 * r + k + 2 ≤ l) :
    ‖cov (ham h (p+r+1) N) (trans h a (p+r) (r+k) X) Y - cov (ham h (p+r+1) N) (trans h a (p+r) r X) Y‖ ≤
      6 * errC J * D * ρ ^ l * ρ⁻¹ ^ (2*r+3) * (2:ℝ)⁻¹ ^ r * (3 * (1 - (2/3) ^ k)) * m * ‖Y‖ := by
  have hS := size_pos J
  have ht := tail_nonneg hh.nonneg
  have hρ0 : 0 < ρ := by linarith
  have hT := capT_ge hh.nonneg
  have hm : 0 ≤ m := by
    have := (norm_nonneg X).trans hb
    by_contra h0
    nlinarith
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (by omega)
    obtain ⟨q, hq⟩ : ∃ q, l = 2 * r + k + 3 + q := ⟨l - (2*r+k+3), by omega⟩
    have h2 := trans_diff hh (a := a) (j := p + r) (by omega) (by omega) (r+k) hX
    have h3 : ‖trans h a (p+r) (r+k+1) X - trans h a (p+r) (r+k) X‖ ≤ 2 * errC J * (2:ℝ)⁻¹ ^ (r+k) * m := by
      refine h2.trans ?_
      calc 4 * size J ^ 3 * tail J * (2:ℝ)⁻¹ ^ (r+k) * ‖X‖ ≤ 4 * size J ^ 3 * tail J * (2:ℝ)⁻¹ ^ (r+k) * (capT J * m) := by
            gcongr
        _ = _ := by unfold errC; ring
    have h4 := cov_small hh (H q (by omega)) (a := p+r+1) (p := p+2*r+k+3) (by omega) (by omega) hT
      ((trans_self hh (a := a) (j := p + r) (by omega) (by omega) (r+k+1) hX).sub
        (trans_self hh (a := a) (j := p + r) (by omega) (by omega) (r+k) hX))
      (Supp.sub ((trans_supp hh (a := a) (j := p + r) (by omega) (by omega) (r+k+1) (by omega) hXs).left (by omega))
        ((trans_supp hh (a := a) (j := p + r) (by omega) (by omega) (r+k) (by omega) hXs).left (by omega)))
      (hY.right (by omega)) h3
    rw [cov_sub] at h4
    have e1 : cov (ham h (p+r+1) N) (trans h a (p+r) (r+(k+1)) X) Y - cov (ham h (p+r+1) N) (trans h a (p+r) r X) Y =
        (cov (ham h (p+r+1) N) (trans h a (p+r) (r+k+1) X) Y - cov (ham h (p+r+1) N) (trans h a (p+r) (r+k) X) Y) +
        (cov (ham h (p+r+1) N) (trans h a (p+r) (r+k) X) Y - cov (ham h (p+r+1) N) (trans h a (p+r) r X) Y) := by
      rw [← add_assoc r k 1]; ring
    rw [e1]
    refine (norm_add_le _ _).trans ((add_le_add h4 h1).trans ?_)
    have h5 : ρ ^ q = ρ ^ l * ρ⁻¹ ^ (2*r+3) * ρ⁻¹ ^ k := by
      rw [mul_assoc, ← pow_add, hq, show 2*r+k+3+q = q + (2*r+3+k) by omega, pow_add, mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hρ0.ne', one_pow, mul_one]
    have h6 : ρ⁻¹ ^ k * (2:ℝ)⁻¹ ^ k ≤ (2/3) ^ k := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ k
      have : ρ⁻¹ ≤ 4/3 := by
        rw [inv_le_comm₀ hρ0 (by norm_num)]
        norm_num
        exact hρ
      linarith
    have h7 : D * ρ ^ q * (3 * (2 * errC J * (2:ℝ)⁻¹ ^ (r+k) * m)) * ‖Y‖ ≤
        6 * errC J * D * ρ ^ l * ρ⁻¹ ^ (2*r+3) * (2:ℝ)⁻¹ ^ r * (2/3) ^ k * m * ‖Y‖ := by
      have he := errC_nonneg hh.nonneg
      calc D * ρ ^ q * (3 * (2 * errC J * (2:ℝ)⁻¹ ^ (r+k) * m)) * ‖Y‖
          = 6 * errC J * D * ρ ^ l * ρ⁻¹ ^ (2*r+3) * (2:ℝ)⁻¹ ^ r * (ρ⁻¹ ^ k * (2:ℝ)⁻¹ ^ k) * m * ‖Y‖ := by
            rw [h5, pow_add]; ring
        _ ≤ _ := by gcongr
    refine (add_le_add h7 le_rfl).trans (le_of_eq ?_)
    rw [pow_succ]
    ring

/-- The covariances of the transferred operators of two operators with the same mean. -/
theorem trans_near (he : errC J * (2:ℝ)⁻¹ ^ r ≤ 1/4) {X X' Y : Physical N} {m : ℝ} (hX : 0 ≤ X) (hX' : 0 ≤ X')
    (hXs : Supp {k | k < p} X) (hXs' : Supp {k | k < p} X') (hb : ‖X‖ ≤ capT J * m) (hb' : ‖X'‖ ≤ capT J * m)
    (hm : mean (ham h a N) X = (m:ℂ)) (hm' : mean (ham h a N) X' = (m:ℂ)) (hY : Supp {k | p + l ≤ k} Y) :
    ‖cov (ham h (p+r+1) N) (trans h a (p+r) r X) Y - cov (ham h (p+r+1) N) (trans h a (p+r) r X') Y‖ ≤
      D * ρ ^ (l - (2*r+2)) * ((1 + errC J * (2:ℝ)⁻¹ ^ r - gain J) * m) * ‖Y‖ := by
  have hS := size_pos J
  have hS4 := size4 hh.nonneg
  have hT := capT_ge hh.nonneg
  have hg := gain_pos J
  have hg1 := gain_le hh.nonneg
  have hR := ham_self hh (p+r+1) N
  have hm0 : 0 ≤ m := by
    have := (norm_nonneg X).trans hb
    by_contra h0
    nlinarith
  have key : ∀ {Z : Physical N}, 0 ≤ Z → Supp {k | k < p} Z → ‖Z‖ ≤ capT J * m → mean (ham h a N) Z = (m:ℂ) →
      ∃ n : ℝ, n ≤ (1 + errC J * (2:ℝ)⁻¹ ^ r - gain J) * m ∧ 0 ≤ trans h a (p+r) r Z - ((gain J * m : ℝ) : ℂ) • (1 : Physical N) ∧
        mean (ham h (p+r+1) N) (trans h a (p+r) r Z - ((gain J * m : ℝ) : ℂ) • (1 : Physical N)) = (n:ℂ) ∧
        ‖trans h a (p+r) r Z - ((gain J * m : ℝ) : ℂ) • (1 : Physical N)‖ ≤ capT J * n := by
    intro Z h1 h2 h3 h4
    have h5 := trans_total hh hap hN hl r h3 h4
    have h6 := trans_self hh (a := a) (j := p + r) (by omega) (by omega) r (IsSelfAdjoint.of_nonneg h1)
    obtain ⟨h7, h8⟩ := trans_bounds hh (a := a) (j := p + r) (by omega) (by omega) le_rfl h1 h2
    set μ := (mean (ham h (p+r+1) N) (trans h a (p+r) r Z)).re with hμ
    have h9 : |m - μ| ≤ errC J * (2:ℝ)⁻¹ ^ r * m := by
      have e := (Complex.abs_re_le_norm _).trans h5
      rwa [Complex.sub_re, Complex.ofReal_re] at e
    obtain ⟨h10, h11⟩ := abs_le.1 h9
    have h12 : errC J * (2:ℝ)⁻¹ ^ r * m ≤ 1/4 * m := mul_le_mul_of_nonneg_right he hm0
    have hμ1 : 3/4 * m ≤ μ := by linarith
    have hgm : gain J * m ≤ 1/2 * m := mul_le_mul_of_nonneg_right hg1 hm0
    have h13 : 0 ≤ trans h a (p+r) r Z - ((gain J * m : ℝ) : ℂ) • (1 : Physical N) := by
      refine sub_nonneg.2 ((scalar_mono ?_).trans h7)
      unfold gain
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    refine ⟨μ - gain J * m, by linarith, h13, ?_, ?_⟩
    · rw [mean_sub, mean_smul, mean_unit hR, mean_real hR h6]; push_cast; ring
    · have h14 : ‖trans h a (p+r) r Z - ((gain J * m : ℝ) : ℂ) • (1 : Physical N)‖ ≤ size J ^ 4 * μ := by
        refine norm_le_of (IsSelfAdjoint.of_nonneg h13) (mul_nonneg (by positivity) (by linarith)) ?_ ?_
        · refine le_trans ?_ h13
          have e := scalar_mono (N := N) (show -(size J ^ 4 * μ) ≤ 0 by
            have : 0 ≤ size J ^ 4 * μ := mul_nonneg (by positivity) (by linarith)
            linarith)
          rwa [Complex.ofReal_zero, zero_smul] at e
        · refine le_trans (sub_le_self _ ?_) h8
          have e := scalar_mono (N := N) (show 0 ≤ gain J * m by positivity)
          rwa [Complex.ofReal_zero, zero_smul] at e
      refine h14.trans ?_
      unfold capT
      have e1 : μ ≤ 8 * (μ - gain J * m) := by linarith
      calc size J ^ 4 * μ ≤ size J ^ 4 * (8 * (μ - gain J * m)) := mul_le_mul_of_nonneg_left e1 (by positivity)
        _ = _ := by ring
  obtain ⟨n, a1, a2, a3, a4⟩ := key hX hXs hb hm
  obtain ⟨n', b1, b2, b3, b4⟩ := key hX' hXs' hb' hm'
  have hs1 := (trans_supp hh (a := a) (j := p + r) (by omega) (by omega) r (by omega) hXs).sub
    (Supp.scalar ((gain J * m : ℝ) : ℂ))
  have hs2 := (trans_supp hh (a := a) (j := p + r) (by omega) (by omega) r (by omega) hXs').sub
    (Supp.scalar ((gain J * m : ℝ) : ℂ))
  have h1 := cov_pair hh (H (l - (2*r+2)) (by omega)) (a := p+r+1) (p := p+r+r+2) (by omega) (by omega) (by linarith) a2 b2 hs1
    hs2 (hY.right (by omega)) a3 b3 a4 b4 a1 b1
  rwa [cov_sub, cov_sub, cov_scalar hR, sub_zero, sub_zero] at h1

end Step

/-- The induction step. -/
theorem step (hh : Links J h) {D ρ : ℝ} {r l : ℕ} (hl : 2 * r + 2 ≤ l) (hρ : 3/4 ≤ ρ) (hρ1 : ρ ≤ 1) (hD : 0 ≤ D)
    (c1 : 37 * errC J * (2:ℝ)⁻¹ ^ r ≤ gain J / 2) (c2 : 1 - gain J / 2 ≤ (1 - gain J / 4) * ρ ^ (2*r+3))
    (c3 : 64 * errC J * 2 ^ r ≤ gain J * D) (H : ∀ l' < l, Dec h (capT J) D ρ l') : Dec h (capT J) D ρ l := by
  intro a p X X' Y m hap hN hXs hXs' hY hX hX' hm hm' hb hb'
  have hρ0 : 0 < ρ := by linarith
  have hT := capT_ge hh.nonneg
  have hg := gain_pos J
  have hg1 := gain_le hh.nonneg
  have he0 := errC_nonneg hh.nonneg
  have hK := ham_self hh a N
  have hR := ham_self hh (p+r+1) N
  have hm0 : 0 ≤ m := by
    have := (norm_nonneg X).trans hb
    by_contra h0
    nlinarith
  have he : errC J * (2:ℝ)⁻¹ ^ r ≤ 1/4 := by nlinarith
  obtain ⟨k, hk⟩ : ∃ k, l = 2 * r + 2 + k := ⟨l - (2*r+2), by omega⟩
  have a1 := trans_close hh hap hN hl (r+k) (by omega) hb hY
  have b1 := trans_close hh hap hN hl (r+k) (by omega) hb' hY
  have a2 := trans_total hh hap hN hl (r+k) hb hm
  have b2 := trans_total hh hap hN hl (r+k) hb' hm'
  have a3 := trans_far hh hap hN hl hρ hρ1 hD H (IsSelfAdjoint.of_nonneg hX) hXs hb hY k (by omega)
  have b3 := trans_far hh hap hN hl hρ hρ1 hD H (IsSelfAdjoint.of_nonneg hX') hXs' hb' hY k (by omega)
  have h4 := trans_near hh hap hN hl hρ hρ1 hD H he hX hX' hXs hXs' hb hb' hm hm' hY
  have hy := mean_norm hR Y
  set R := ham h (p+r+1) N with hRdef
  set U := trans h a (p+r) (r+k) X with hU
  set U' := trans h a (p+r) (r+k) X' with hU'
  set V := trans h a (p+r) r X with hV
  set V' := trans h a (p+r) r X' with hV'
  set δ := errC J * (2:ℝ)⁻¹ ^ (r+k) * m with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hY0 := norm_nonneg Y
  -- the decomposition
  have e1 : mean (ham h a N) (X * Y) - mean (ham h a N) (X' * Y) =
      (mean (ham h a N) (X * Y) - mean R (U * Y)) - (mean (ham h a N) (X' * Y) - mean R (U' * Y)) -
      ((m:ℂ) - mean R U) * mean R Y + ((m:ℂ) - mean R U') * mean R Y + (cov R U Y - cov R V Y) - (cov R U' Y - cov R V' Y) +
      (cov R V Y - cov R V' Y) := by unfold cov; ring
  have a4 : ‖((m:ℂ) - mean R U) * mean R Y‖ ≤ δ * ‖Y‖ := by
    rw [norm_mul]; exact mul_le_mul a2 hy (norm_nonneg _) hδ0
  have b4 : ‖((m:ℂ) - mean R U') * mean R Y‖ ≤ δ * ‖Y‖ := by
    rw [norm_mul]; exact mul_le_mul b2 hy (norm_nonneg _) hδ0
  have hsum : ‖mean (ham h a N) (X * Y) - mean (ham h a N) (X' * Y)‖ ≤ 4 * (δ * ‖Y‖) +
      2 * (6 * errC J * D * ρ ^ l * ρ⁻¹ ^ (2*r+3) * (2:ℝ)⁻¹ ^ r * (3 * (1 - (2/3) ^ k)) * m * ‖Y‖) +
      D * ρ ^ (l - (2*r+2)) * ((1 + errC J * (2:ℝ)⁻¹ ^ r - gain J) * m) * ‖Y‖ := by
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add a1 b1)) a4)) b4)) a3)) b3)) h4).trans
      (le_of_eq ?_)
    ring
  refine hsum.trans ?_
  -- the three parts
  have hsig : 0 < ρ ^ l * ρ⁻¹ ^ (2*r+3) := by positivity
  have p1 : ρ ^ (l - (2*r+2)) ≤ ρ ^ l * ρ⁻¹ ^ (2*r+3) := by
    have e2 : ρ ^ l * ρ⁻¹ ^ (2*r+3) = ρ ^ (l - (2*r+2)) * ρ⁻¹ := by
      have e3 : ρ ^ (2*r+2) * ρ⁻¹ ^ (2*r+2) = 1 := by rw [← mul_pow, mul_inv_cancel₀ hρ0.ne', one_pow]
      rw [hk, show 2*r+2+k-(2*r+2) = k by omega, pow_add, show 2*r+3 = (2*r+2)+1 by ring, pow_succ _ (2*r+2),
        mul_mul_mul_comm, e3, one_mul]
    rw [e2]
    exact le_mul_of_one_le_right (by positivity) (one_le_inv_iff₀.2 ⟨hρ0, hρ1⟩)
  have p2 : 4 * (errC J * (2:ℝ)⁻¹ ^ (r+k)) ≤ gain J / 4 * (D * ρ ^ l) := by
    have e2 : (2:ℝ)⁻¹ ^ (r+k) = 4 * 2 ^ r * (2:ℝ)⁻¹ ^ l := by
      rw [hk, show 2*r+2+k = r + 2 + (r+k) by ring, pow_add _ (r+2), pow_add _ r 2, inv_pow (2:ℝ) r]
      field_simp
      norm_num
    have e3 : (2:ℝ)⁻¹ ^ l ≤ ρ ^ l := pow_le_pow_left₀ (by norm_num) (by linarith) l
    calc 4 * (errC J * (2:ℝ)⁻¹ ^ (r+k)) = 1/4 * (64 * errC J * 2 ^ r) * (2:ℝ)⁻¹ ^ l := by rw [e2]; ring
      _ ≤ 1/4 * (gain J * D) * ρ ^ l := by gcongr
      _ = _ := by ring
  have p3 : D * (ρ ^ l * ρ⁻¹ ^ (2*r+3)) * (1 - gain J / 2) ≤ D * ρ ^ l * (1 - gain J / 4) := by
    calc D * (ρ ^ l * ρ⁻¹ ^ (2*r+3)) * (1 - gain J / 2)
        ≤ D * (ρ ^ l * ρ⁻¹ ^ (2*r+3)) * ((1 - gain J / 4) * ρ ^ (2*r+3)) := by gcongr
      _ = _ := by rw [inv_pow]; field_simp
  have hq : (0:ℝ) ≤ (2/3) ^ k := by positivity
  have p4 : 2 * (6 * errC J * D * ρ ^ l * ρ⁻¹ ^ (2*r+3) * (2:ℝ)⁻¹ ^ r * (3 * (1 - (2/3) ^ k))) ≤
      D * (ρ ^ l * ρ⁻¹ ^ (2*r+3)) * (36 * (errC J * (2:ℝ)⁻¹ ^ r)) := by
    have e2 : 0 ≤ D * (ρ ^ l * ρ⁻¹ ^ (2*r+3)) * (36 * (errC J * (2:ℝ)⁻¹ ^ r)) * (2/3) ^ k := by positivity
    calc _ = D * (ρ ^ l * ρ⁻¹ ^ (2*r+3)) * (36 * (errC J * (2:ℝ)⁻¹ ^ r)) -
          D * (ρ ^ l * ρ⁻¹ ^ (2*r+3)) * (36 * (errC J * (2:ℝ)⁻¹ ^ r)) * (2/3) ^ k := by ring
      _ ≤ _ := by linarith
  have p5 : D * ρ ^ (l - (2*r+2)) * (1 + errC J * (2:ℝ)⁻¹ ^ r - gain J) ≤
      D * (ρ ^ l * ρ⁻¹ ^ (2*r+3)) * (1 + errC J * (2:ℝ)⁻¹ ^ r - gain J) := by
    have : 0 ≤ errC J * (2:ℝ)⁻¹ ^ r := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p1 hD) (by linarith)
  have p6 : D * (ρ ^ l * ρ⁻¹ ^ (2*r+3)) * (36 * (errC J * (2:ℝ)⁻¹ ^ r)) +
      D * (ρ ^ l * ρ⁻¹ ^ (2*r+3)) * (1 + errC J * (2:ℝ)⁻¹ ^ r - gain J) ≤ D * (ρ ^ l * ρ⁻¹ ^ (2*r+3)) * (1 - gain J / 2) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hfin : 4 * (errC J * (2:ℝ)⁻¹ ^ (r+k)) +
      2 * (6 * errC J * D * ρ ^ l * ρ⁻¹ ^ (2*r+3) * (2:ℝ)⁻¹ ^ r * (3 * (1 - (2/3) ^ k))) +
      D * ρ ^ (l - (2*r+2)) * (1 + errC J * (2:ℝ)⁻¹ ^ r - gain J) ≤ D * ρ ^ l := by
    have : gain J / 4 * (D * ρ ^ l) + D * ρ ^ l * (1 - gain J / 4) = D * ρ ^ l := by ring
    linarith
  calc _ = (4 * (errC J * (2:ℝ)⁻¹ ^ (r+k)) +
      2 * (6 * errC J * D * ρ ^ l * ρ⁻¹ ^ (2*r+3) * (2:ℝ)⁻¹ ^ r * (3 * (1 - (2/3) ^ k))) +
      D * ρ ^ (l - (2*r+2)) * (1 + errC J * (2:ℝ)⁻¹ ^ r - gain J)) * (m * ‖Y‖) := by rw [hδ]; ring
    _ ≤ D * ρ ^ l * (m * ‖Y‖) := mul_le_mul_of_nonneg_right hfin (by positivity)
    _ = _ := by ring

/-- Constants for the induction. -/
theorem constants (hJ : 0 ≤ J) : ∃ (r : ℕ) (ρ D : ℝ), 3/4 ≤ ρ ∧ ρ < 1 ∧ 0 < D ∧ 37 * errC J * (2:ℝ)⁻¹ ^ r ≤ gain J / 2 ∧
    1 - gain J / 2 ≤ (1 - gain J / 4) * ρ ^ (2*r+3) ∧ 64 * errC J * 2 ^ r ≤ gain J * D ∧ 2 * capT J ≤ D * ρ ^ (2*r+2) := by
  have hg := gain_pos J
  have hg1 := gain_le hJ
  have he := errC_nonneg hJ
  have hT := capT_ge hJ
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (show 0 < gain J / 2 / (37 * errC J + 1) by positivity)
    (show (2:ℝ)⁻¹ < 1 by norm_num)
  have hn : (0:ℝ) < 2 * r + 3 := by positivity
  set δ := gain J / (4 * (2 * r + 3)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1/4 := by
    rw [hδ, div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  have hb : 1 - (2 * r + 3) * δ ≤ (1 - δ) ^ (2*r+3) := by
    have := one_add_mul_le_pow (show (-2:ℝ) ≤ -δ by linarith) (2*r+3)
    push_cast at this
    rw [← sub_eq_add_neg] at this
    linarith
  have hb2 : (2 * r + 3) * δ = gain J / 4 := by rw [hδ]; field_simp
  have hρ0 : 0 < 1 - δ := by linarith
  refine ⟨r, 1 - δ, 64 * errC J * 2 ^ r / gain J + 2 * capT J / (1 - δ) ^ (2*r+2), by linarith, by linarith, by positivity,
    ?_, ?_, ?_, ?_⟩
  · have h1 := hr.le
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [show (0:ℝ) < (2:ℝ)⁻¹ ^ r by positivity]
  · rw [hb2] at hb
    have : (1 - gain J / 4) * (1 - gain J / 4) ≤ (1 - gain J / 4) * (1 - δ) ^ (2*r+3) :=
      mul_le_mul_of_nonneg_left hb (by linarith)
    nlinarith
  · rw [mul_add, mul_div_cancel₀ _ hg.ne']
    have : 0 ≤ gain J * (2 * capT J / (1 - δ) ^ (2*r+2)) := by positivity
    linarith
  · rw [add_mul, div_mul_cancel₀ _ (by positivity)]
    have : 0 ≤ 64 * errC J * 2 ^ r / gain J * (1 - δ) ^ (2*r+2) := by positivity
    linarith

/-- The estimate `Dec` for all distances, with constants that depend only on J. -/
theorem dec_all {J : ℝ} (hJ : 0 ≤ J) : ∃ (ρ D : ℝ), 3/4 ≤ ρ ∧ ρ < 1 ∧ 0 < D ∧
    ∀ (N : ℕ) (h : ℕ → Physical N), Links J h → ∀ l, Dec h (capT J) D ρ l := by
  obtain ⟨r, ρ, D, h1, h2, h3, h4, h5, h6, h7⟩ := constants hJ
  refine ⟨ρ, D, h1, h2, h3, fun N h hh l => ?_⟩
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    by_cases hl : 2 * r + 2 ≤ l
    · exact step hh hl h1 h2.le h3.le h4 h5 h6 ih
    · intro a p X X' Y m _ _ _ _ _ _ _ _ _ hb hb'
      have hK := ham_self hh a N
      have hT := capT_ge hJ
      have hρ0 : 0 < ρ := by linarith
      have hm0 : 0 ≤ m := by
        have := (norm_nonneg X).trans hb
        by_contra h0
        nlinarith
      have e1 : ‖mean (ham h a N) (X * Y)‖ ≤ capT J * m * ‖Y‖ :=
        (mean_norm hK _).trans ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
      have e2 : ‖mean (ham h a N) (X' * Y)‖ ≤ capT J * m * ‖Y‖ :=
        (mean_norm hK _).trans ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hb' (norm_nonneg _)))
      have e3 : ρ ^ (2*r+2) ≤ ρ ^ l := pow_le_pow_of_le_one hρ0.le h2.le (by omega)
      have e4 : 2 * capT J ≤ D * ρ ^ l := h7.trans (mul_le_mul_of_nonneg_left e3 h3.le)
      calc _ ≤ capT J * m * ‖Y‖ + capT J * m * ‖Y‖ := (norm_sub_le _ _).trans (add_le_add e1 e2)
        _ = 2 * capT J * (m * ‖Y‖) := by ring
        _ ≤ D * ρ ^ l * (m * ‖Y‖) := mul_le_mul_of_nonneg_right e4 (by positivity)
        _ = _ := by ring

/-- Correlations decay exponentially in every open chain of links, uniformly in the length and in the links of norm at most J. -/
theorem clustering {J : ℝ} (hJ : 0 ≤ J) : ∃ (ρ D : ℝ), 3/4 ≤ ρ ∧ ρ < 1 ∧ 0 < D ∧
    ∀ (N : ℕ) (h : ℕ → Physical N), Links J h → ∀ (p l : ℕ), p + l ≤ N → ∀ X Y : Physical N, Supp {k | k < p} X →
      Supp {k | p + l ≤ k} Y → ‖cov (ham h 0 N) X Y‖ ≤ 6 * D * ρ ^ l * ‖X‖ * ‖Y‖ := by
  obtain ⟨ρ, D, h1, h2, h3, H⟩ := dec_all hJ
  refine ⟨ρ, D, h1, h2, h3, fun N h hh p l hN X Y hX hY => ?_⟩
  have hc : ∀ {Z : Physical N}, IsSelfAdjoint Z → Supp {k | k < p} Z → ‖Z‖ ≤ ‖X‖ →
      ‖cov (ham h 0 N) Z Y‖ ≤ D * ρ ^ l * (3 * ‖X‖) * ‖Y‖ := fun hZ hs hz =>
    cov_small hh (H N h hh l) (Nat.zero_le p) hN (capT_ge hJ) hZ hs hY hz
  -- real and imaginary part
  obtain ⟨A, hA⟩ : ∃ A : Physical N, A = (2:ℂ)⁻¹ • (X + Xᴴ) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Physical N, B = (2:ℂ)⁻¹ • (Complex.I • (Xᴴ - X)) := ⟨_, rfl⟩
  have h2 : (2:ℂ)⁻¹ = (((2:ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have hs := hX.star
  have e0 : X = A + Complex.I • B := by
    rw [hA, hB]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  have a1 : IsSelfAdjoint A := by
    rw [hA, h2]
    refine smul_self _ ?_
    change (X + Xᴴ)ᴴ = _
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  have b1 : IsSelfAdjoint B := by
    rw [hB, h2]
    refine smul_self _ ?_
    change (Complex.I • (Xᴴ - X))ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I,
      neg_smul, ← smul_neg, neg_sub]
  have hn : ‖Xᴴ‖ = ‖X‖ := Matrix.l2_opNorm_conjTranspose X
  have a2 : ‖A‖ ≤ ‖X‖ := by
    rw [hA, norm_smul]
    have := norm_add_le X Xᴴ
    rw [hn] at this
    norm_num
    linarith
  have b2 : ‖B‖ ≤ ‖X‖ := by
    rw [hB, norm_smul, norm_smul, Complex.norm_I, one_mul]
    have := norm_sub_le Xᴴ X
    rw [hn] at this
    norm_num
    linarith
  have a3 := hc a1 (hA ▸ (hX.add hs).smul _) a2
  have b3 := hc b1 (hB ▸ ((hs.sub hX).smul _).smul _) b2
  have e1 : cov (ham h 0 N) X Y = cov (ham h 0 N) A Y + Complex.I * cov (ham h 0 N) B Y := by
    have e2 := cov_add (ham h 0 N) A (Complex.I • B) Y
    rwa [← e0, cov_smul] at e2
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  linarith

#print axioms step
#print axioms dec_all
#print axioms clustering
end XXZ.AnnalsGibbs.TBA.Bridge.Clu
end
