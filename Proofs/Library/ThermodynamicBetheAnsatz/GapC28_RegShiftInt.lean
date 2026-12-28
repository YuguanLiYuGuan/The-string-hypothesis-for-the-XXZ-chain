import AnnalsGibbs.ClaudeTBAImp

/-!
The functions F_ij in the proof of Lemma 6.4 (13c_distinct.tex:94-104, 134-148).

1. (6.9) and (6.10) imply the Plücker relation F_ij F_kl - F_ik F_jl + F_il F_jk = 0 for all integers i, j, k, l, with F_ij
   extended by antisymmetry, wherever the endpoint factors of the four indices do not vanish.
2. At δ = 0 the functions F_ij with nonzero indices i < j are holomorphic and not identically zero, and
   F_0d = A_d exp(b f_+) + B_d exp(b f_-) with nonzero meromorphic germs A_d, B_d for d ≥ 2.
3. If G has a simple pole at zero, then E = e^G grows along a ray faster than every power and satisfies no polynomial relation
   of any degree over the germs meromorphic at zero.  This holds for E = exp(b(f_+ - f_-)), b ≠ 0, at an irrational angle.

The statements on F_ij in 1 and 2 are for an easy-plane angle, φ(w) = sinh(w/2), and assume `Impurity α z Z` (Lemma 6.3, (6.7)
at b = 0, (6.9), (6.10)); those in 2 also assume that α is irrational.  The statements in 3 have no premise from the paper.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Imp
open Raw (phiH)
open Plane

variable {α z : ℝ} {Z : ℕ → ℝ → ℂ → ℂ}

/-! ### The Plücker relations -/

/-- F_ij extended by antisymmetry: F_ij = Z_{j-i}(δ + (i+j)η) for i < j, F_ji = -F_ij and F_ii = 0. -/
def FA (α : ℝ) (Z : ℕ → ℝ → ℂ → ℂ) (i j : ℤ) (b : ℝ) (δ : ℂ) : ℂ := FF α Z i j b δ - FF α Z j i b δ

theorem FA_of_lt {i j : ℤ} (h : i < j) (b : ℝ) (δ : ℂ) : FA α Z i j b δ = FF α Z i j b δ := by
  unfold FA; rw [FF_of_ge (not_lt.2 h.le), sub_zero]

theorem FA_swap (i j : ℤ) (b : ℝ) (δ : ℂ) : FA α Z j i b δ = -FA α Z i j b δ := by unfold FA; ring

theorem FA_self (i : ℤ) (b : ℝ) (δ : ℂ) : FA α Z i i b δ = 0 := by unfold FA; ring

/-- F_{ij}(δ + 2pη) = F_{i+p,j+p}(δ) for every integer p. -/
theorem FF_shift_int (p i j : ℤ) (b : ℝ) (δ : ℂ) : FF α Z i j b (δ + 2 * p * eta α) = FF α Z (i+p) (j+p) b δ := by
  unfold FF
  rw [show (j + p - (i + p)) = j - i by ring,
    show δ + 2 * p * eta α + (i + j) * eta α = δ + (((i+p : ℤ) : ℂ) + ((j+p : ℤ) : ℂ)) * eta α by push_cast; ring]
  simp only [add_lt_add_iff_right]

theorem reg_shift_int (p i : ℤ) (δ : ℂ) : Reg α i (δ + 2 * p * eta α) ↔ Reg α (i+p) δ := by
  unfold Reg
  rw [show δ + 2 * p * eta α + 2 * i * eta α = δ + 2 * ((i+p : ℤ) : ℂ) * eta α by push_cast; ring]

namespace Impurity
variable (hZ : Impurity α z Z)
include hZ

theorem FA_diff {i j : ℤ} (b : ℝ) {δ : ℂ} (h1 : Reg α i δ) (h2 : Reg α j δ) : DifferentiableAt ℂ (FA α Z i j b) δ :=
  (hZ.FF_diff b h1 h2).sub (hZ.FF_diff b h2 h1)

/-- All F_ac with indices a, c > p are the 2 × 2 minors of the two rows F_{p,·}, F_{p+1,·}, divided by F_{p,p+1}. -/
theorem minor (b : ℝ) {p q : ℤ} {δ : ℂ} (hr : ∀ m : ℤ, p - 1 ≤ m → m ≤ q → Reg α m δ) {a c : ℤ} (ha : p + 1 ≤ a)
    (hc : p + 1 ≤ c) (haq : a ≤ q) (hcq : c ≤ q) : FF α Z p (p+1) b δ * FA α Z a c b δ =
      FF α Z p a b δ * FF α Z (p+1) c b δ - FF α Z (p+1) a b δ * FF α Z p c b δ := by
  have lt : ∀ {a c : ℤ}, p + 1 ≤ a → a < c → c ≤ q → FF α Z p (p+1) b δ * FF α Z a c b δ =
      FF α Z p a b δ * FF α Z (p+1) c b δ - FF α Z (p+1) a b δ * FF α Z p c b δ := by
    intro a c h1 h2 h3
    obtain ⟨v, rfl⟩ : ∃ v : ℕ, a = v + p := ⟨(a - p).toNat, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, c = d + p := ⟨(c - p).toNat, by omega⟩
    have k := (hZ.pair b v (by omega) d (by omega) (δ + 2 * p * eta α) fun m h4 h5 =>
      (reg_shift_int p m δ).2 (hr (m+p) (by omega) (by omega))).1
    simp only [FF_shift_int, zero_add] at k
    rw [add_comm 1 p] at k
    exact k.symm
  rcases lt_trichotomy a c with h | h | h
  · rw [FA_of_lt h]; exact lt ha h hcq
  · subst h; rw [FA_self]; ring
  · rw [FA_swap c a, FA_of_lt h]; linear_combination -(lt hc h haq)

/-- **The Plücker relations** (13c_distinct.tex:98-101): F_ij F_kl - F_ik F_jl + F_il F_jk = 0 for all integers i, j, k, l,
wherever the endpoint factors of the four indices do not vanish.  Premise: `Impurity α z Z`, of which (6.9), (6.10) and the
holomorphy are used. -/
theorem plucker_all (b : ℝ) (i j k l : ℤ) {δ : ℂ} (hi : Reg α i δ) (hj : Reg α j δ) (hk : Reg α k δ) (hl : Reg α l δ) :
    FA α Z i j b δ * FA α Z k l b δ - FA α Z i k b δ * FA α Z j l b δ + FA α Z i l b δ * FA α Z j k b δ = 0 := by
  obtain ⟨p, h1, h2, h3, h4⟩ : ∃ p : ℤ, p + 1 ≤ i ∧ p + 1 ≤ j ∧ p + 1 ≤ k ∧ p + 1 ≤ l :=
    ⟨min (min i j) (min k l) - 1, by omega, by omega, by omega, by omega⟩
  obtain ⟨q, g1, g2, g3, g4⟩ : ∃ q : ℤ, i ≤ q ∧ j ≤ q ∧ k ≤ q ∧ l ≤ q :=
    ⟨max (max i j) (max k l), by omega, by omega, by omega, by omega⟩
  refine zero_of_near ({i, j, k, l} : Finset ℤ) (s := 0) (f := fun δ =>
    FA α Z i j b δ * FA α Z k l b δ - FA α Z i k b δ * FA α Z j l b δ + FA α Z i l b δ * FA α Z j k b δ) (fun δ hδ => ?_) ?_
    (reg_four.2 ⟨hi, hj, hk, hl⟩)
  · obtain ⟨r1, r2, r3, r4⟩ := reg_four.1 hδ
    exact (((hZ.FA_diff b r1 r2).mul (hZ.FA_diff b r3 r4)).sub ((hZ.FA_diff b r1 r3).mul (hZ.FA_diff b r2 r4))).add
      ((hZ.FA_diff b r1 r4).mul (hZ.FA_diff b r2 r3))
  · have hr : ∀ᶠ δ in 𝓝[≠] (0:ℂ), ∀ m ∈ Finset.Icc (p-1) q, Reg α m δ :=
      (Finset.eventually_all _).2 fun m _ => reg_near m 0
    filter_upwards [hr] with δ hδ
    have hr' : ∀ m : ℤ, p - 1 ≤ m → m ≤ q → Reg α m δ := fun m h5 h6 => hδ m (Finset.mem_Icc.2 ⟨h5, h6⟩)
    have hC : FF α Z p (p+1) b δ ≠ 0 := by
      have h5 := hZ.plus_ne b (δ := δ + 2 * p * eta α) ((reg_shift_int p 0 δ).2 (hr' _ (by omega) (by omega)))
        ((reg_shift_int p 1 δ).2 (hr' _ (by omega) (by omega)))
      rw [FF_shift_int, zero_add, add_comm 1 p] at h5
      exact h5
    have e1 := hZ.minor b hr' h1 h2 g1 g2
    have e2 := hZ.minor b hr' h3 h4 g3 g4
    have e3 := hZ.minor b hr' h1 h3 g1 g3
    have e4 := hZ.minor b hr' h2 h4 g2 g4
    have e5 := hZ.minor b hr' h1 h4 g1 g4
    have e6 := hZ.minor b hr' h2 h3 g2 g3
    refine mul_left_cancel₀ (pow_ne_zero 2 hC) ?_
    calc FF α Z p (p+1) b δ ^ 2 *
          (FA α Z i j b δ * FA α Z k l b δ - FA α Z i k b δ * FA α Z j l b δ + FA α Z i l b δ * FA α Z j k b δ)
        = (FF α Z p (p+1) b δ * FA α Z i j b δ) * (FF α Z p (p+1) b δ * FA α Z k l b δ) -
            (FF α Z p (p+1) b δ * FA α Z i k b δ) * (FF α Z p (p+1) b δ * FA α Z j l b δ) +
            (FF α Z p (p+1) b δ * FA α Z i l b δ) * (FF α Z p (p+1) b δ * FA α Z j k b δ) := by ring
      _ = FF α Z p (p+1) b δ ^ 2 * 0 := by rw [e1, e2, e3, e4, e5, e6]; ring

/-! ### The functions at δ = 0 -/

/-- "At δ = 0 all F_ij with distinct nonzero indices are holomorphic and not identically zero" (13c_distinct.tex:134-138), for
irrational α.  Premise: `Impurity α z Z`. -/
theorem at_zero (hi : Irrational α) (b : ℝ) {i j : ℤ} (h : i < j) (hi0 : i ≠ 0) (hj0 : j ≠ 0) :
    AnalyticAt ℂ (FF α Z i j b) 0 ∧ ∀ᶠ δ in 𝓝[≠] 0, FF α Z i j b δ ≠ 0 :=
  ⟨hZ.FF_an b (reg_zero hi hi0) (reg_zero hi hj0), hZ.ne_near hi b h (reg_zero hi hi0) (reg_zero hi hj0)⟩

/-- F_0d = A_d exp(b f_+) + B_d exp(b f_-) near δ = 0 with A_d = F_{-1,d}/F_{-1,1}, B_d = F_{1,d}/F_{-1,1}, f_± = f(δ ± η); for
d ≥ 2 both coefficients are meromorphic at zero and different from zero nearby (13c_distinct.tex:138-145), for irrational α.
Premise: `Impurity α z Z`. -/
theorem linear (hi : Irrational α) (b : ℝ) {d : ℕ} (hd : 2 ≤ d) :
    (∀ᶠ δ in 𝓝[≠] (0:ℂ), FF α Z 0 d b δ =
      FF α Z (-1) d b δ / FF α Z (-1) 1 b δ * Complex.exp (b * fI α (δ + eta α)) +
        FF α Z 1 d b δ / FF α Z (-1) 1 b δ * Complex.exp (b * fI α (δ - eta α))) ∧
    (MeromorphicAt (fun δ => FF α Z (-1) d b δ / FF α Z (-1) 1 b δ) 0 ∧
      ∀ᶠ δ in 𝓝[≠] (0:ℂ), FF α Z (-1) d b δ / FF α Z (-1) 1 b δ ≠ 0) ∧
    MeromorphicAt (fun δ => FF α Z 1 d b δ / FF α Z (-1) 1 b δ) 0 ∧
      ∀ᶠ δ in 𝓝[≠] (0:ℂ), FF α Z 1 d b δ / FF α Z (-1) 1 b δ ≠ 0 := by
  have hd0 : ((d : ℕ) : ℤ) ≠ 0 := by omega
  obtain ⟨a1, n1⟩ := hZ.at_zero hi b (show (-1:ℤ) < 1 by norm_num) (by norm_num) one_ne_zero
  obtain ⟨a2, n2⟩ := hZ.at_zero hi b (show (-1:ℤ) < (d:ℤ) by omega) (by norm_num) hd0
  obtain ⟨a3, n3⟩ := hZ.at_zero hi b (show (1:ℤ) < (d:ℤ) by omega) one_ne_zero hd0
  refine ⟨?_, ⟨a2.meromorphicAt.div a1.meromorphicAt, ?_⟩, a3.meromorphicAt.div a1.meromorphicAt, ?_⟩
  · filter_upwards [n1, reg_near (α := α) (-1) 0, reg_near (α := α) 0 0, reg_near (α := α) 1 0,
      reg_near (α := α) (d : ℤ) 0] with δ h0 r1 r2 r3 r4
    have k := hZ.three (by omega : 1 ≤ d) b r1 r2 r3 r4
    rw [hZ.FF_plus b r2 r3, hZ.FF_minus b r1 r2] at k
    field_simp
    linear_combination k
  · filter_upwards [n1, n2] with δ h1 h2 using div_ne_zero h2 h1
  · filter_upwards [n1, n3] with δ h1 h2 using div_ne_zero h2 h1

end Impurity

/-! ### Transcendence -/

/-- If δ G(δ) → r ≠ 0 as δ → 0, then Re G(tr) ≥ 1/(2t) for small t > 0. -/
theorem ray_re {r : ℂ} (hr : r ≠ 0) {G : ℂ → ℂ} (hG : Tendsto (fun δ => δ * G δ) (𝓝[≠] 0) (𝓝 r)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 1 / (2 * t) ≤ (G (t * r)).re := by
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

/-- E = e^G grows along the ray faster than any power: t^m |E(tr)| → ∞ as t ↓ 0 for every m. -/
theorem ray_grows {r : ℂ} (hr : r ≠ 0) {G : ℂ → ℂ} (hG : Tendsto (fun δ => δ * G δ) (𝓝[≠] 0) (𝓝 r)) (m : ℕ) :
    Tendsto (fun t : ℝ => t ^ m * ‖Complex.exp (G (t * r))‖) (𝓝[>] 0) atTop := by
  have h2 : Tendsto (fun t : ℝ => (2 * t)⁻¹) (𝓝[>] 0) atTop := by
    have h3 : Tendsto (fun t : ℝ => 2⁻¹ * t⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num)
    exact h3.congr fun t => by rw [mul_inv]
  have h3 := ((Real.tendsto_exp_div_pow_atTop m).comp h2).const_mul_atTop (show (0:ℝ) < (2 ^ m)⁻¹ by positivity)
  refine tendsto_atTop_mono' _ ?_ h3
  filter_upwards [self_mem_nhdsWithin, ray_re hr hG] with t ht h4
  have ht' : 0 < t := ht
  rw [Complex.norm_exp]
  have h5 : (2 ^ m)⁻¹ * (Real.exp (2 * t)⁻¹ / (2 * t)⁻¹ ^ m) = t ^ m * Real.exp (2 * t)⁻¹ := by
    rw [inv_pow, div_inv_eq_mul, mul_pow]
    field_simp
  change (2 ^ m)⁻¹ * (Real.exp (2 * t)⁻¹ / (2 * t)⁻¹ ^ m) ≤ _
  rw [h5]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  rwa [← one_div]

/-- **Transcendence over the meromorphic germs** (13c_distinct.tex:146-148): if δ G(δ) → r ≠ 0 as δ → 0 and Σ_{k ≤ n} c_k E^k = 0
near zero for E = e^G and germs c_0, …, c_n meromorphic at zero, then all c_k vanish near zero. -/
theorem transc_all {r : ℂ} (hr : r ≠ 0) {G : ℂ → ℂ} (hG : Tendsto (fun δ => δ * G δ) (𝓝[≠] 0) (𝓝 r)) (n : ℕ) :
    ∀ {c : ℕ → ℂ → ℂ}, (∀ k ≤ n, MeromorphicAt (c k) 0) →
      (∀ᶠ δ in 𝓝[≠] 0, ∑ k ∈ Finset.range (n+1), c k δ * Complex.exp (G δ) ^ k = 0) → ∀ k ≤ n, ∀ᶠ δ in 𝓝[≠] 0, c k δ = 0 := by
  have hR := ray_re hr hG
  have small : ∀ {c : ℂ → ℂ}, RaySmall r c → RaySmall r (fun δ => c δ * Complex.exp (-G δ)) := fun {c} hc =>
    hc.of_le (B := 1) (by
      filter_upwards [self_mem_nhdsWithin, hR] with t ht h3
      have ht' : 0 < t := ht
      rw [norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Complex.norm_exp, Complex.neg_re]
      refine Real.exp_le_one_iff.2 (neg_nonpos.2 (le_trans ?_ h3))
      positivity)
  have hs : ∀ (n : ℕ) {c : ℕ → ℂ → ℂ}, (∀ k ≤ n, MeromorphicAt (c k) 0) → RaySmall r (fun δ =>
      (∑ k ∈ Finset.range (n+1), c k δ * Complex.exp (G δ) ^ k) * Complex.exp (-((n+1 : ℕ) * G δ))) := by
    intro n
    induction n with
    | zero =>
      intro c hc
      refine (raySmall_exp hr hR (hc 0 le_rfl)).congr hr (Eventually.of_forall fun δ => ?_)
      simp
    | succ n ih =>
      intro c hc
      refine ((small (ih fun k hk => hc k (by omega))).add (raySmall_exp hr hR (hc (n+1) le_rfl))).congr hr
        (Eventually.of_forall fun δ => ?_)
      rw [Finset.sum_range_succ, add_mul]
      congr 1
      · rw [mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      · rw [← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
  induction n with
  | zero =>
    intro c hc h k hk
    obtain rfl : k = 0 := by omega
    filter_upwards [h] with δ h1
    simpa using h1
  | succ n ih =>
    intro c hc h
    have top : ∀ᶠ δ in 𝓝[≠] 0, c (n+1) δ = 0 := by
      refine RaySmall.eq_zero hr (hc (n+1) le_rfl) ((hs n (c := fun k => -c k) fun k hk => (hc k (by omega)).neg).congr hr ?_)
      filter_upwards [h] with δ h1
      rw [Finset.sum_range_succ] at h1
      have h2 : Complex.exp (G δ) ^ (n+1) * Complex.exp (-((n+1 : ℕ) * G δ)) = 1 := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      linear_combination Complex.exp (-((n+1 : ℕ) * G δ)) * h1 - c (n+1) δ * h2
    intro k hk
    rcases Nat.lt_or_ge n k with h1 | h1
    · obtain rfl : k = n + 1 := by omega
      exact top
    · refine ih (fun k hk => hc k (by omega)) ?_ k h1
      filter_upwards [h, top] with δ h2 h3
      rw [Finset.sum_range_succ, h3, zero_mul, add_zero] at h2
      exact h2

/-- For b ≠ 0 and irrational α, E = exp(b(f_+ - f_-)) grows faster than any power along the ray through r = -2b sinh η, and it
satisfies no polynomial relation over the germs meromorphic at zero (13c_distinct.tex:146-148). -/
theorem EI_transc (hi : Irrational α) {b : ℝ} (hb : b ≠ 0) :
    (∀ m : ℕ, Tendsto (fun t : ℝ => t ^ m * ‖EI α b (t * (b * (-2 * Complex.sinh (eta α))))‖) (𝓝[>] 0) atTop) ∧
    ∀ (n : ℕ) {c : ℕ → ℂ → ℂ}, (∀ k ≤ n, MeromorphicAt (c k) 0) →
      (∀ᶠ δ in 𝓝[≠] 0, ∑ k ∈ Finset.range (n+1), c k δ * EI α b δ ^ k = 0) → ∀ k ≤ n, ∀ᶠ δ in 𝓝[≠] 0, c k δ = 0 := by
  have hr : (b : ℂ) * (-2 * Complex.sinh (eta α)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hb) (mul_ne_zero (by norm_num) (sinh_eta_ne hi))
  have hG : Tendsto (fun δ => δ * ((b:ℂ) * (fI α (δ + eta α) - fI α (δ - eta α)))) (𝓝[≠] 0)
      (𝓝 ((b : ℂ) * (-2 * Complex.sinh (eta α)))) := ((gap_tendsto hi).const_mul (b:ℂ)).congr fun δ => by ring
  exact ⟨fun m => ray_grows hr hG m, fun n => transc_all hr hG n⟩

#print axioms Impurity.plucker_all
#print axioms Impurity.linear
#print axioms EI_transc

end XXZ.AnnalsGibbs.TBA.Imp
end
