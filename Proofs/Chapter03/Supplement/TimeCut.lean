import Bridge.CluDec

/-! 03_gibbs.tex 425. Adapt the cut and covariance decomposition from
Bridge.CluDec, keeping a separate bound at each remaining distance.
No exponential estimate is used in this file. -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace XXZ.AnnalsGibbs.TBA.Bridge.Clu
open Step61.Site.Fusion.Spin.Pass Product Gibbs Gibbs.Bond Gibbs.Centered
variable {N : ℕ} {J : ℝ} {h : ℕ → Physical N} {C : ℕ → ℝ}

def gapSum (C : ℕ → ℝ) (l r k : ℕ) : ℝ :=
  ∑ i ∈ range k, (2:ℝ)⁻¹ ^ (r+i) * C (l - (2*r+i+3))

section
variable (hh : Links J h) {r l a p : ℕ} (hap : a ≤ p) (hN : p + l ≤ N) (hl : 2 * r + 2 ≤ l)
variable (H : ∀ q, Dec h (capT J) (C q) 1 q)
include hh hap hN hl H

theorem gap_telescoping {X Y : Physical N} {m : ℝ} (hX : IsSelfAdjoint X) (hXs : Supp {k | k < p} X) (hb : ‖X‖ ≤ capT J * m)
    (hY : Supp {k | p + l ≤ k} Y) (k : ℕ) (hk : 2 * r + k + 2 ≤ l) :
    ‖cov (ham h (p+r+1) N) (trans h a (p+r) (r+k) X) Y - cov (ham h (p+r+1) N) (trans h a (p+r) r X) Y‖ ≤
      6 * errC J * gapSum C l r k * m * ‖Y‖ := by
  have hS := size_pos J
  have ht := tail_nonneg hh.nonneg
  have hT := capT_ge hh.nonneg
  have hm : 0 ≤ m := by
    have := (norm_nonneg X).trans hb
    by_contra h0
    nlinarith
  induction k with
  | zero => simp [gapSum]
  | succ k ih =>
    have h1 := ih (by omega)
    obtain ⟨q, hq⟩ : ∃ q, l = 2 * r + k + 3 + q := ⟨l - (2*r+k+3), by omega⟩
    have h2 := trans_diff hh (a := a) (j := p + r) (by omega) (by omega) (r+k) hX
    have h3 : ‖trans h a (p+r) (r+k+1) X - trans h a (p+r) (r+k) X‖ ≤ 2 * errC J * (2:ℝ)⁻¹ ^ (r+k) * m := by
      refine h2.trans ?_
      calc 4 * size J ^ 3 * tail J * (2:ℝ)⁻¹ ^ (r+k) * ‖X‖ ≤ 4 * size J ^ 3 * tail J * (2:ℝ)⁻¹ ^ (r+k) * (capT J * m) := by
            gcongr
        _ = _ := by unfold errC; ring
    have h4 := cov_small hh (H q) (a := p+r+1) (p := p+2*r+k+3) (by omega) (by omega) hT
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
    have e2 : q = l - (2*r+k+3) := by omega
    rw [one_pow, mul_one, e2]
    apply le_of_eq
    unfold gapSum
    rw [sum_range_succ]
    ring

theorem gap_near (he : errC J * (2:ℝ)⁻¹ ^ r ≤ 1/4) {X X' Y : Physical N} {m : ℝ} (hX : 0 ≤ X) (hX' : 0 ≤ X')
    (hXs : Supp {k | k < p} X) (hXs' : Supp {k | k < p} X') (hb : ‖X‖ ≤ capT J * m) (hb' : ‖X'‖ ≤ capT J * m)
    (hm : mean (ham h a N) X = (m:ℂ)) (hm' : mean (ham h a N) X' = (m:ℂ)) (hY : Supp {k | p + l ≤ k} Y) :
    ‖cov (ham h (p+r+1) N) (trans h a (p+r) r X) Y - cov (ham h (p+r+1) N) (trans h a (p+r) r X') Y‖ ≤
      C (l - (2*r+2)) * (1:ℝ) ^ (l - (2*r+2)) * ((1 + errC J * (2:ℝ)⁻¹ ^ r - gain J) * m) * ‖Y‖ := by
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
  have h1 := cov_pair hh (H (l - (2*r+2))) (a := p+r+1) (p := p+r+r+2) (by omega) (by omega) (by linarith) a2 b2 hs1
    hs2 (hY.right (by omega)) a3 b3 a4 b4 a1 b1
  rwa [cov_sub, cov_sub, cov_scalar hR, sub_zero, sub_zero] at h1

end

/-- One step, prior to applying any exponential majorant. -/
theorem gap_dec (hh : Links J h) {l r : ℕ} (hl : 2*r+2 ≤ l)
    (he : errC J * (2:ℝ)⁻¹ ^ r ≤ 1/4)
    (H : ∀ q, Dec h (capT J) (C q) 1 q) :
    Dec h (capT J) ((1 + errC J * (2:ℝ)⁻¹ ^ r - gain J) * C (l - (2*r+2)) +
      12 * errC J * gapSum C l r (l - (2*r+2)) +
      4 * errC J * (2:ℝ)⁻¹ ^ (l - (r+2))) 1 l := by
  intro a p X X' Y m hap hN hXs hXs' hY hX hX' hm hm' hb hb'
  have hT := capT_ge hh.nonneg
  have he0 := errC_nonneg hh.nonneg
  have hR := ham_self hh (p+r+1) N
  have hm0 : 0 ≤ m := by
    have := (norm_nonneg X).trans hb
    by_contra h0
    nlinarith
  obtain ⟨k, hk⟩ : ∃ k, l = 2 * r + 2 + k := ⟨l - (2*r+2), by omega⟩
  have a1 := trans_close hh hap hN hl (r+k) (by omega) hb hY
  have b1 := trans_close hh hap hN hl (r+k) (by omega) hb' hY
  have a2 := trans_total hh hap hN hl (r+k) hb hm
  have b2 := trans_total hh hap hN hl (r+k) hb' hm'
  have a3 := gap_telescoping hh hap hN hl H (IsSelfAdjoint.of_nonneg hX) hXs hb hY k (by omega)
  have b3 := gap_telescoping hh hap hN hl H (IsSelfAdjoint.of_nonneg hX') hXs' hb' hY k (by omega)
  have h4 := gap_near hh hap hN hl H he hX hX' hXs hXs' hb hb' hm hm' hY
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
      2 * (6 * errC J * gapSum C l r k * m * ‖Y‖) +
      C (l - (2*r+2)) * (1:ℝ) ^ (l - (2*r+2)) * ((1 + errC J * (2:ℝ)⁻¹ ^ r - gain J) * m) * ‖Y‖ := by
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add a1 b1)) a4)) b4)) a3)) b3)) h4).trans
      (le_of_eq ?_)
    ring
  refine hsum.trans ?_
  rw [show l - (r+2) = r+k by omega, show l - (2*r+2) = k by omega, one_pow, one_pow, hδ]
  exact le_of_eq (by ring)

#print axioms gap_dec
end XXZ.AnnalsGibbs.TBA.Bridge.Clu

