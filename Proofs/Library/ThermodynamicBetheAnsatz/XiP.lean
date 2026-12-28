import AnnalsGibbs.ClaudeTBAThmI
import AnnalsGibbs.ClaudeTBAClo
import Mathlib.MeasureTheory.Integral.Indicator

/-!
Lemma 5.1 and (5.3) in probability for 0 < α ≤ 1/2 (09_segments.tex, Section 5.1), from (3.15), for a table of any length Λ.

A segment (0,D_r), D_r = u_r + v_r, is split at its interior maximum into two children of lengths u_r and v_r.  Along a sequence
of samples with the limits `PtL` the quantities a_L, a_R and ξ have the exponents -g_U, -g_V and -(g_U+g_V), and those of a child
of length one vanish (`gaps_small`).  The gaps are positive at almost every point, so |ξ| + |a_L| + |a_R| < e^{-N(rate-ε)} for
large N (`XiP.xi_ae`).  Hence the area of the points of a compact set K at which this fails tends to zero along the sequence, and
`prob_plane` excludes the event that the area is at least δ.  Since these areas are at most that of K, their means tend to zero.

(5.3) for the limit potential is `ED_zero` for Λ = ⊤ and `E_zero_rational` for Λ = J, and the same argument gives (5.3) in
probability for the potentials of the roots.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Seg
open scoped LogQuad

variable {α : ℝ}

/-- |ξ| + |a_L| + |a_R| of (eq:children) for the segment (0,D_r) at w = ζ - D_r η, ζ = x + i(φ_D+y), split at the interior maximum
k = u_r (σ_r y > 0) or k = v_r (σ_r y < 0). -/
def xiSum (e : ℕ → ℂ → ℂ) (Q : ℂ → ℂ) (α : ℝ) (r : ℕ) (p : ℝ × ℝ) : ℝ :=
  let w := wP α r p
  let q := fun l : ℕ => Q (w + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I)
  let k := if 0 < (row α r).σ * p.2 then (row α r).u else (row α r).v
  ‖Seg.xi (fun l => e l w) q 0 k ((row α r).u + (row α r).v)‖ + ‖Seg.aL (fun l => e l w) q 0 k ((row α r).u + (row α r).v)‖ +
    ‖Seg.aR (fun l => e l w) q 0 k ((row α r).u + (row α r).v)‖

/-- The product B_ik A_kj h_i h_j of the denominators of ξ, a_L and a_R at the same point. -/
def xiDen (e : ℕ → ℂ → ℂ) (Q : ℂ → ℂ) (α : ℝ) (r : ℕ) (p : ℝ × ℝ) : ℂ :=
  let w := wP α r p
  let q := fun l : ℕ => Q (w + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I)
  let k := if 0 < (row α r).σ * p.2 then (row α r).u else (row α r).v
  Seg.Fu (fun l => e l w) q 1 (k+1) * Seg.Fu (fun l => e l w) q k ((row α r).u + (row α r).v) *
    (e 0 w * e ((row α r).u + (row α r).v) w)

/-- The rate: the smaller of the gaps of the children longer than one. -/
def rate (α : ℝ) (H : ℕ → ℝ → ℝ) (r : ℕ) (p : ℝ × ℝ) : ℝ :=
  min (if (row α r).u = 1 then 1 else gU α H r p.1 |p.2|) (if (row α r).v = 1 then 1 else gV α H r p.1 |p.2|)

namespace XiP

/-! ### The sum at one point -/

/-- ξ, a_L and a_R do not change if all h_l are multiplied by a constant c ≠ 0 and all Q_l by a sign. -/
theorem xi_hom (h Q : ℕ → ℂ) {c ς : ℂ} (hc : c ≠ 0) (hς : ς * ς = 1) (i k j : ℕ) :
    Seg.xi (fun l => c * h l) (fun l => ς * Q l) i k j = Seg.xi h Q i k j ∧
    Seg.aL (fun l => c * h l) (fun l => ς * Q l) i k j = Seg.aL h Q i k j ∧
    Seg.aR (fun l => c * h l) (fun l => ς * Q l) i k j = Seg.aR h Q i k j := by
  have h1 : ∀ A B C D : ℂ, c * A * (c * B) / (c * C * (c * D)) = A * B / (C * D) := fun A B C D => by
    rw [mul_mul_mul_comm c A, mul_mul_mul_comm c C, mul_div_mul_left _ _ (mul_ne_zero hc hc)]
  unfold Seg.xi Seg.aL Seg.aR
  simp only [Fu_sign _ _ hς, Fu_mul]
  exact ⟨h1 _ _ _ _, h1 _ _ _ _, h1 _ _ _ _⟩

/-- |ξ| + |a_L| + |a_R| for the segment (0,j) at w, split at k. -/
def xS (e : ℕ → ℂ → ℂ) (Q : ℂ → ℂ) (t : ℝ) (k j : ℕ) (w : ℂ) : ℝ :=
  ‖Seg.xi (fun l => e l w) (fun l : ℕ => Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I)) 0 k j‖ +
    ‖Seg.aL (fun l => e l w) (fun l : ℕ => Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I)) 0 k j‖ +
    ‖Seg.aR (fun l => e l w) (fun l : ℕ => Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I)) 0 k j‖

theorem xiSum_eq (e : ℕ → ℂ → ℂ) (Q : ℂ → ℂ) (α : ℝ) (r : ℕ) (p : ℝ × ℝ) : xiSum e Q α r p =
    if 0 < (row α r).σ * p.2 then xS e Q (π*α) (row α r).u ((row α r).u + (row α r).v) (wP α r p)
      else xS e Q (π*α) (row α r).v ((row α r).u + (row α r).v) (wP α r p) := by
  unfold xiSum xS
  split_ifs <;> rfl

/-- The denominators for the segment (0,j) at w, split at k. -/
def xD (e : ℕ → ℂ → ℂ) (Q : ℂ → ℂ) (t : ℝ) (k j : ℕ) (w : ℂ) : ℂ :=
  Seg.Fu (fun l => e l w) (fun l : ℕ => Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I)) 1 (k+1) *
    Seg.Fu (fun l => e l w) (fun l : ℕ => Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I)) k j * (e 0 w * e j w)

theorem xiDen_eq (e : ℕ → ℂ → ℂ) (Q : ℂ → ℂ) (α : ℝ) (r : ℕ) (p : ℝ × ℝ) : xiDen e Q α r p =
    if 0 < (row α r).σ * p.2 then xD e Q (π*α) (row α r).u ((row α r).u + (row α r).v) (wP α r p)
      else xD e Q (π*α) (row α r).v ((row α r).u + (row α r).v) (wP α r p) := by
  unfold xiDen xD
  split_ifs <;> rfl

section Per
variable {t : ℝ} {e k : ℕ → ℂ → ℂ} {Q : ℂ → ℂ} (he : EdgeP t e k)
  (hQ : ∃ ς : ℂ, ς * ς = 1 ∧ ∀ w, Q (w + (2 * π : ℝ) * Complex.I) = ς * Q w)
include he hQ

theorem xS_per (m j : ℕ) (w : ℂ) : xS e Q t m j (w + (2 * π : ℝ) * Complex.I) = xS e Q t m j w := by
  obtain ⟨ς, h1, h2⟩ := he.per
  obtain ⟨ς', h3, h4⟩ := hQ
  have h0 : ς ≠ 0 := by rw [← norm_ne_zero_iff, h1]; exact one_ne_zero
  have e1 : (fun l : ℕ => Q (w + (2 * π : ℝ) * Complex.I + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I)) =
      fun l : ℕ => ς' * Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) := by
    funext l; rw [← h4]; congr 1; ring
  obtain ⟨a1, a2, a3⟩ := xi_hom (fun l => e l w) (fun l : ℕ => Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I)) h0 h3 0 m j
  unfold xS
  rw [e1]
  simp only [h2]
  rw [a1, a2, a3]

theorem xS_zper (i j : ℕ) (w : ℂ) (m : ℤ) : xS e Q t i j (w + m * ((2 * π : ℝ) * Complex.I)) = xS e Q t i j w :=
  (Function.Periodic.int_mul (f := xS e Q t i j) (c := ((2 * π : ℝ) : ℂ) * Complex.I) (xS_per he hQ i j) m) w

theorem xD_per (m j : ℕ) (w : ℂ) : (xD e Q t m j (w + (2 * π : ℝ) * Complex.I) = 0) = (xD e Q t m j w = 0) := by
  obtain ⟨ς, h1, h2⟩ := he.per
  obtain ⟨ς', h3, h4⟩ := hQ
  have h0 : ς ≠ 0 := by rw [← norm_ne_zero_iff, h1]; exact one_ne_zero
  have e1 : (fun l : ℕ => Q (w + (2 * π : ℝ) * Complex.I + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I)) =
      fun l : ℕ => ς' * Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) := by
    funext l; rw [← h4]; congr 1; ring
  unfold xD
  rw [e1]
  simp only [h2, Fu_sign _ _ h3, Fu_mul]
  simp [h0]

theorem xD_zper (i j : ℕ) (w : ℂ) (m : ℤ) : (xD e Q t i j (w + m * ((2 * π : ℝ) * Complex.I)) = 0) = (xD e Q t i j w = 0) :=
  (Function.Periodic.int_mul (f := fun w => (xD e Q t i j w = 0)) (c := ((2 * π : ℝ) : ℂ) * Complex.I) (xD_per he hQ i j) m) w

end Per

/-! ### Exponential smallness -/

theorem sma_lt {N : ℕ → ℝ} {a : ℕ → ℂ} {y ρ ε : ℝ} (hN : Tendsto N atTop atTop) (h : Seg.Sma N a y)
    (hy : (∀ᶠ L in atTop, a L = 0) ∨ ρ ≤ -y) (hε : 0 < ε) : ∀ᶠ L in atTop, ‖a L‖ < Real.exp (-(N L) * (ρ - ε)) := by
  have h0 : ∀ {b : ℕ → ℂ}, (∀ᶠ L in atTop, b L = 0) → ∀ᶠ L in atTop, ‖b L‖ < Real.exp (-(N L) * (ρ - ε)) := fun h =>
    h.mono fun L hL => by rw [hL, norm_zero]; exact Real.exp_pos _
  rcases hy with hy | hy
  · exact h0 hy
  rcases h with h | ⟨⟨h1, h2⟩, h3⟩
  · exact h0 h
  have h4 : y < -(ρ - ε) := by linarith
  filter_upwards [h1, h2.eventually (gt_mem_nhds h4), hN.eventually_gt_atTop 0] with L a1 a2 a3
  rw [← Real.log_lt_iff_lt_exp (norm_pos_iff.2 a1)]
  unfold Seg.lg at a2
  rw [div_lt_iff₀ a3] at a2
  linarith

/-- The sum is smaller than e^{-N(ρ-ε)} for large N if each of the two gaps is at least ρ or belongs to a child of length one. -/
theorem sum_small {N : ℕ → ℝ} {e q : ℕ → ℕ → ℂ} {k j : ℕ} {g1 g2 ρ ε : ℝ} (hN : Tendsto N atTop atTop)
    (h : Ptw.Small N e q 0 k j g1 g2) (h1 : k = 1 ∨ (0 < g1 ∧ ρ ≤ g1)) (h2 : k + 1 = j ∨ (0 < g2 ∧ ρ ≤ g2)) (hε : 0 < ε) :
    ∀ᶠ L in atTop, ‖Seg.xi (e L) (q L) 0 k j‖ + ‖Seg.aL (e L) (q L) 0 k j‖ + ‖Seg.aR (e L) (q L) 0 k j‖ <
      Real.exp (-(N L) * (ρ - ε)) := by
  have c1 : (∀ᶠ L in atTop, Seg.xi (e L) (q L) 0 k j = 0) ∨ ρ ≤ -(-(g1 + g2)) := by
    rcases h1 with rfl | h1
    · left; exact Eventually.of_forall fun L => by unfold Seg.xi; rw [Nat.zero_add, Fu_self, zero_mul, zero_div]
    rcases h2 with rfl | h2
    · left; exact Eventually.of_forall fun L => by unfold Seg.xi; rw [Fu_self, mul_zero, zero_div]
    right; linarith [h1.1, h2.2]
  have c2 : (∀ᶠ L in atTop, Seg.aL (e L) (q L) 0 k j = 0) ∨ ρ ≤ -(-g1) := by
    rcases h1 with rfl | h1
    · left; exact Eventually.of_forall fun L => by unfold Seg.aL; rw [Nat.zero_add, Fu_self, zero_mul, zero_div]
    right; linarith [h1.2]
  have c3 : (∀ᶠ L in atTop, Seg.aR (e L) (q L) 0 k j = 0) ∨ ρ ≤ -(-g2) := by
    rcases h2 with rfl | h2
    · left; exact Eventually.of_forall fun L => by unfold Seg.aR; rw [Fu_self, zero_mul, zero_div]
    right; linarith [h2.2]
  have hε2 : 0 < ε/2 := by linarith
  filter_upwards [sma_lt hN h.xi c1 hε2, sma_lt hN h.aL c2 hε2, sma_lt hN h.aR c3 hε2,
    hN.eventually_ge_atTop (4/ε)] with L a1 a2 a3 a4
  have a5 : 2 ≤ N L * (ε/2) := by
    have := mul_le_mul_of_nonneg_right a4 hε2.le
    have e1 : 4/ε * (ε/2) = 2 := by field_simp; norm_num
    linarith
  have a6 : 3 ≤ Real.exp (N L * (ε/2)) := by linarith [Real.add_one_le_exp (N L * (ε/2))]
  have a7 : Real.exp (-(N L) * (ρ - ε)) = Real.exp (N L * (ε/2)) * Real.exp (-(N L) * (ρ - ε/2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [a7]
  have a8 := mul_le_mul_of_nonneg_right a6 (Real.exp_pos (-(N L) * (ρ - ε/2))).le
  linarith

/-! ### Lemma 5.1 along a sequence of samples -/

section Seq
variable {Λ : ℕ∞} {H : ℕ → ℝ → ℝ} {V : ℝ → ℝ → ℝ} {N κ : ℕ → ℝ} {e k : ℕ → ℕ → ℂ → ℂ} {Q : ℕ → ℂ → ℂ}

theorem rate_le (α : ℝ) (H : ℕ → ℝ → ℝ) (r : ℕ) (p : ℝ × ℝ) :
    ((row α r).u ≠ 1 → rate α H r p ≤ gU α H r p.1 |p.2|) ∧ ((row α r).v ≠ 1 → rate α H r p ≤ gV α H r p.1 |p.2|) := by
  unfold rate
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [ite_eq_right h]; exact min_le_left _ _
  · rw [ite_eq_right h]; exact min_le_right _ _

/-- The denominators B_ik and A_kj do not vanish for large N: by (3.15) both have finite exponents. -/
theorem den_ne (hL : IsLen α Λ) {x s : ℝ} {N : ℕ → ℝ} {e q : ℕ → ℕ → ℂ} (h : PtF α H Λ x s N e q) {R : ℕ} (hR : 1 ≤ R)
    (hΛ : (R:ℕ∞) ≤ Λ) {y : ℝ} (hy0 : y ≠ 0) (hy : |y| < π * (row α R).c) (hs : s = y + (row α R).σ * π * (row α R).d) :
    (0 < (row α R).σ * y → ∀ᶠ L in atTop, Seg.Fu (e L) (q L) 1 ((row α R).u + 1) ≠ 0 ∧
      Seg.Fu (e L) (q L) (row α R).u ((row α R).u + (row α R).v) ≠ 0) ∧
    ((row α R).σ * y < 0 → ∀ᶠ L in atTop, Seg.Fu (e L) (q L) 1 ((row α R).v + 1) ≠ 0 ∧
      Seg.Fu (e L) (q L) (row α R).v ((row α R).u + (row α R).v) ≠ 0) := by
  obtain ⟨tU, tV⟩ := Ptw.ty_row hL h hR hΛ
  have hcA : π * (row α R).c ≤ π * (row α R).A :=
    mul_le_mul_of_nonneg_left ((hL.adm hR hΛ).inv R le_rfl).c_le Real.pi_pos.le
  have hd : (row α R).d = (row α R).A - (row α R).c := rfl
  obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
  refine ⟨fun h2 => ?_, fun h2 => ?_⟩
  · have b : |y - (row α R).σ * π * (row α R).c| < π * (row α R).c ∧ |y - (row α R).σ * π * (row α R).A| < π * (row α R).A := by
      rcases sg_cases α R with h3 | h3 <;> rw [h3] at h2 ⊢ <;> constructor <;> rw [abs_lt] <;> constructor <;> linarith
    have h3 : s + 2 * ((0:ℕ):ℝ) * (π*α) = (y - (row α R).σ * π * (row α R).c) + (row α R).σ * π * (row α R).A + ((0:ℤ):ℝ) * (2*π) := by
      rw [hs, hd]; push_cast; ring
    obtain ⟨n, h4⟩ := tU.right h3
    have h5 := (tU.ab 0 0 _ b.1 h3).2.1
    have h6 := (tV.ab (0 + (row α R).u) n (y - (row α R).σ * π * (row α R).A) b.2 (by rw [h4]; ring)).1.1
    simp only [Nat.zero_add] at h5 h6
    exact h5.and h6
  · have b : |y + (row α R).σ * π * (row α R).A| < π * (row α R).A ∧ |y + (row α R).σ * π * (row α R).c| < π * (row α R).c := by
      rcases sg_cases α R with h3 | h3 <;> rw [h3] at h2 ⊢ <;> constructor <;> rw [abs_lt] <;> constructor <;> linarith
    have h3 : s + 2 * ((0:ℕ):ℝ) * (π*α) = (y + (row α R).σ * π * (row α R).A) + -((row α R).σ * π * (row α R).c) + ((0:ℤ):ℝ) * (2*π) := by
      rw [hs, hd]; push_cast; ring
    obtain ⟨n, h4⟩ := tV.right h3
    have h5 := (tV.ab 0 0 _ b.1 h3).2.1
    have h6 := (tU.ab (0 + (row α R).v) n (y + (row α R).σ * π * (row α R).c) b.2 (by rw [h4]; ring)).1.1
    simp only [Nat.zero_add] at h5 h6
    rw [Nat.add_comm (row α R).v (row α R).u] at h6
    exact h5.and h6

/-- At almost every point of the strip |y| < πc_R the denominators do not vanish and the sum is smaller than e^{-N(rate - ε)} for
all large members of a sequence with the limits `PtL`. -/
theorem xi_ae (hL : IsLen α Λ) (he : ∀ L, EdgeP (π*α) (e L) (k L))
    (hQ : ∀ L, ∃ ς : ℂ, ς * ς = 1 ∧ ∀ w, Q L (w + (2 * π : ℝ) * Complex.I) = ς * Q L w)
    {R : ℕ} (hR : 1 ≤ R) (hΛ : (R:ℕ∞) ≤ Λ) (hG : ∀ r, 1 ≤ r → r ≤ R → Gap α H r)
    (h : ∀ᵐ p : ℝ × ℝ, PtL α H Λ (V p.1) p.1 p.2 N κ (fun L l => e L l (wL (p.1, π + p.2)))
      (fun L l => Q L (wL (p.1, π + p.2) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α R).c →
      ∀ᶠ L in atTop, xiDen (e L) (Q L) α R p ≠ 0 ∧ xiSum (e L) (Q L) α R p < Real.exp (-(N L) * (rate α H R p - ε)) := by
  have h1 := Pos_ae (α := α) (H := H) (R := R+1) fun r h1 h2 => hG r h1 (by omega)
  filter_upwards [ae_ne_zero, ae_sh ((row α R).σ * π * (row α R).d) h1,
    ae_sh ((row α R).σ * π * (row α R).d) h] with p a0 a1 a2 hp
  have hs : p.2 + (row α R).σ * π * (row α R).d + 2 * ((0:ℕ):ℝ) * (π*α) =
      p.2 + (row α R).σ * π * (row α R).d + ((0:ℤ):ℝ) * (2*π) := by push_cast; ring
  obtain ⟨_, g1, g2⟩ := a1 R hR (Nat.lt_succ_self R) 0 0 p.2 hp hs
  obtain ⟨⟨b1, b2⟩, _⟩ := gaps_small hL a2.toPtF hR hΛ a1 a0 hp rfl
  obtain ⟨m, hm⟩ := wP_eq α R 0 0 (x := p.1) hs
  have hm' : wL (p.1, π + (p.2 + (row α R).σ * π * (row α R).d)) = wP α R p + m * ((2 * π : ℝ) * Complex.I) := by
    rw [← hm]; push_cast; ring
  obtain ⟨r1, r2⟩ := rate_le α H R p
  have c1 : (row α R).u = 1 ∨ (0 < gU α H R p.1 |p.2| ∧ rate α H R p ≤ gU α H R p.1 |p.2|) := by
    by_cases hu : (row α R).u = 1
    · exact Or.inl hu
    · exact Or.inr ⟨g1 hu, r1 hu⟩
  have c2 : (row α R).v = 1 ∨ (0 < gV α H R p.1 |p.2| ∧ rate α H R p ≤ gV α H R p.1 |p.2|) := by
    by_cases hv : (row α R).v = 1
    · exact Or.inl hv
    · exact Or.inr ⟨g2 hv, r2 hv⟩
  have hw : ∀ (i j L : ℕ), xS (e L) (Q L) (π*α) i j (wL (p.1, π + (p.2 + (row α R).σ * π * (row α R).d))) =
      xS (e L) (Q L) (π*α) i j (wP α R p) := fun i j L => by rw [hm', xS_zper (he L) (hQ L)]
  have hw2 : ∀ (i j L : ℕ), (xD (e L) (Q L) (π*α) i j (wL (p.1, π + (p.2 + (row α R).σ * π * (row α R).d))) = 0) =
      (xD (e L) (Q L) (π*α) i j (wP α R p) = 0) := fun i j L => by rw [hm', xD_zper (he L) (hQ L)]
  have hσy : (row α R).σ * p.2 ≠ 0 := mul_ne_zero (by rcases sg_cases α R with h | h <;> rw [h] <;> norm_num) a0
  obtain ⟨d1, d2⟩ := den_ne hL a2.toPtF hR hΛ a0 hp rfl
  rcases lt_or_gt_of_ne hσy with h3 | h3
  · filter_upwards [sum_small a2.hN (b2 h3) c2 (c1.imp (fun h => by rw [h, add_comm]) id) hε, d2 h3] with L hL' hD
    rw [xiSum_eq, ite_eq_right (not_lt.2 h3.le), ← hw, xiDen_eq, ite_eq_right (not_lt.2 h3.le), Ne, ← hw2]
    exact ⟨mul_ne_zero (mul_ne_zero hD.1 hD.2) (mul_ne_zero (a2.he L _) (a2.he L _)), hL'⟩
  · filter_upwards [sum_small a2.hN (b1 h3) c1 (c2.imp (fun h => by rw [h]) id) hε, d1 h3] with L hL' hD
    rw [xiSum_eq, ite_eq_left h3, ← hw, xiDen_eq, ite_eq_left h3, Ne, ← hw2]
    exact ⟨mul_ne_zero (mul_ne_zero hD.1 hD.2) (mul_ne_zero (a2.he L _) (a2.he L _)), hL'⟩

end Seq

/-! ### Measurability -/

section Meas
variable {e : ℕ → ℂ → ℂ} {Q : ℂ → ℂ}

theorem Fu_meas {h q : ℕ → ℂ → ℂ} (hh : ∀ l, Measurable (h l)) (hq : ∀ l, Measurable (q l)) (i j : ℕ) :
    Measurable fun w => Fu (fun l => h l w) (fun l => q l w) i j := by
  unfold Fu Yr
  exact ((hq i).mul (hq j)).mul (Finset.measurable_fun_sum _ fun l _ => (hh l).div ((hq l).mul (hq (l+1))))

theorem xS_meas (he : ∀ l, Measurable (e l)) (hQ : Measurable Q) (t : ℝ) (k j : ℕ) : Measurable (xS e Q t k j) := by
  have hq : ∀ l : ℕ, Measurable fun w : ℂ => Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) := fun l => hQ.comp (by fun_prop)
  have hF : ∀ a b : ℕ, Measurable fun w : ℂ =>
      Fu (fun l => e l w) (fun l : ℕ => Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I)) a b := fun a b => Fu_meas he hq a b
  have h1 : ∀ {A B C D : ℂ → ℂ}, Measurable A → Measurable B → Measurable C → Measurable D →
      Measurable fun w => ‖A w * B w / (C w * D w)‖ := fun a b c d => ((a.mul b).div (c.mul d)).norm
  exact ((h1 (hF (0+1) k) (hF (k+1) j) (hF (0+1) (k+1)) (hF k j)).add (h1 (hF (0+1) k) (hF 0 j) (hF k j) (he 0))).add
    (h1 (hF (k+1) j) (hF (0+1) (j+1)) (hF (0+1) (k+1)) (he j))

theorem wP_meas (α : ℝ) (r : ℕ) : Measurable (wP α r) := by unfold wP; fun_prop

theorem xiSum_meas (he : ∀ l, Measurable (e l)) (hQ : Measurable Q) (α : ℝ) (r : ℕ) : Measurable (xiSum e Q α r) := by
  rw [show xiSum e Q α r = _ from funext fun p => xiSum_eq e Q α r p]
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) ((xS_meas he hQ _ _ _).comp (wP_meas α r))
    ((xS_meas he hQ _ _ _).comp (wP_meas α r))

theorem xD_meas (he : ∀ l, Measurable (e l)) (hQ : Measurable Q) (t : ℝ) (k j : ℕ) : Measurable (xD e Q t k j) := by
  have h1 : ∀ l : ℕ, Measurable fun w => Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) := fun l => hQ.comp (measurable_id.add_const _)
  have h2 := fun i j => Fu_meas (h := e) he h1 i j
  exact ((h2 _ _).mul (h2 _ _)).mul ((he _).mul (he _))

theorem xiDen_meas (he : ∀ l, Measurable (e l)) (hQ : Measurable Q) (α : ℝ) (r : ℕ) : Measurable (xiDen e Q α r) := by
  rw [show xiDen e Q α r = _ from funext fun p => xiDen_eq e Q α r p]
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_const.mul measurable_snd))
    ((xD_meas he hQ _ _ _).comp (wP_meas α r)) ((xD_meas he hQ _ _ _).comp (wP_meas α r))

theorem abs_meas {G : ℝ → ℝ → ℝ} (h : Measurable fun p : ℝ × ℝ => G p.1 p.2) : Measurable fun p : ℝ × ℝ => G p.1 |p.2| :=
  h.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (p.1, |p.2|))

theorem ite_meas {f : ℝ × ℝ → ℝ} (h : Measurable f) (n : ℕ) : Measurable fun p => if n = 1 then (1:ℝ) else f p := by
  by_cases hn : n = 1
  · simp only [hn, ite_true]; exact measurable_const
  · simp only [hn, ite_false]; exact h

theorem rate_meas (α : ℝ) (H : ℕ → ℝ → ℝ) (r : ℕ) : Measurable (rate α H r) := by
  have h1 : Measurable fun p : ℝ × ℝ => gU α H r p.1 |p.2| := abs_meas (gaps_meas r).1
  have h2 : Measurable fun p : ℝ × ℝ => gV α H r p.1 |p.2| := abs_meas (gaps_meas r).2
  exact (ite_meas h1 _).min (ite_meas h2 _)

theorem Qplane_meas {n : ℕ} (r : Fin n → ℂ ⊕ Bool) : Measurable (Qplane r) := by
  have h : ∀ i, Measurable fun w => facP w (r i) := fun i => by
    rcases r i with w' | b
    · change Measurable fun w : ℂ => Complex.sinh ((w - w')/2)
      fun_prop
    · change Measurable fun w : ℂ => Complex.exp (cond b (-1) 1 * (w/2))
      fun_prop
  exact Finset.measurable_fun_prod _ fun i _ => h i

theorem h_meas (e : Ends) (η : ℂ) (L l : ℕ) : Measurable (e.h Complex.sinh Complex.cosh η L l) := by
  have hB : ∀ gm gp : ℝ, Measurable (BEnd Complex.sinh Complex.cosh η gm gp) := fun gm gp =>
    (BEnd_diff η gm gp Complex.differentiable_sinh Complex.differentiable_cosh).continuous.measurable
  cases e with
  | per tw h =>
    change Measurable fun w : ℂ => (tw ^ l)⁻¹ * Complex.sinh (w/2 + l*η) ^ L
    fun_prop
  | op gm gp =>
    have h1 : Measurable (rEnd Complex.sinh Complex.cosh η gm gp l) :=
      Finset.measurable_fun_prod _ fun i _ => ((hB gm gp).comp (by fun_prop)).div ((hB gm gp).comp (by fun_prop))
    change Measurable fun w : ℂ => rEnd Complex.sinh Complex.cosh η gm gp l w * (Complex.sinh (2*(w/2 + l*η)) *
      Complex.sinh (w/2 + l*η) ^ (2*L)) / BEnd Complex.sinh Complex.cosh η gm gp (-(w/2 + l*η))
    exact (h1.mul (by fun_prop)).div ((hB gm gp).comp (by fun_prop))

end Meas

/-! ### Volumes and means -/

/-- Measurable subsets S_k of a compact set, which almost every point of it leaves, have volumes tending to zero. -/
theorem vol_zero {K : Set (ℝ × ℝ)} (hK : IsCompact K) {S : ℕ → Set (ℝ × ℝ)} (hS : ∀ k, MeasurableSet (S k)) (hSK : ∀ k, S k ⊆ K)
    (h : ∀ᵐ p : ℝ × ℝ, p ∈ K → ∀ᶠ k in atTop, p ∉ S k) : Tendsto (fun k => volume (S k)) atTop (𝓝 0) := by
  have h1 := tendsto_measure_of_ae_tendsto_indicator (μ := (volume : Measure (ℝ × ℝ))) atTop MeasurableSet.empty hS
    hK.measurableSet hK.measure_lt_top.ne (Eventually.of_forall hSK) (h.mono fun p hp => by
      by_cases hpK : p ∈ K
      · exact (hp hpK).mono fun k hk => ⟨fun h => absurd h hk, fun h => absurd h (notMem_empty p)⟩
      · exact Eventually.of_forall fun k => ⟨fun h => absurd (hSK k h) hpK, fun h => absurd h (notMem_empty p)⟩)
  rwa [measure_empty] at h1

/-- Bounded functions that tend to zero in probability have means tending to zero. -/
theorem mean_zero {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
    [∀ L, IsProbabilityMeasure (P L)] {f : ∀ L, Ω L → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ⊤) (hf : ∀ L ω, f L ω ≤ C)
    (h : ∀ δ : ℝ≥0∞, 0 < δ → Tendsto (fun L => P L {ω | δ ≤ f L ω}) atTop (𝓝 0)) :
    Tendsto (fun L => ∫⁻ ω, f L ω ∂P L) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have h2 : (0:ℝ≥0∞) < ε/2 := ENNReal.half_pos hε.ne'
  have h3 : Tendsto (fun L => C * P L {ω | ε/2 ≤ f L ω}) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (h _ h2) (Or.inr hC)
    rwa [mul_zero] at this
  filter_upwards [ENNReal.tendsto_nhds_zero.1 h3 _ h2] with L hL
  calc ∫⁻ ω, f L ω ∂P L ≤ ∫⁻ ω, (ε/2 + {ω | ε/2 ≤ f L ω}.indicator (fun _ => C) ω) ∂P L := by
        refine lintegral_mono fun ω => ?_
        by_cases hω : ω ∈ {ω | ε/2 ≤ f L ω}
        · rw [indicator_of_mem hω]; exact (hf L ω).trans le_add_self
        · rw [indicator_of_notMem hω, add_zero]; exact (not_le.1 hω).le
    _ = ε/2 + C * P L {ω | ε/2 ≤ f L ω} := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_const MeasurableSet.of_discrete]
    _ ≤ ε/2 + ε/2 := by gcongr
    _ = ε := ENNReal.add_halves ε

/-! ### The two forms of (5.3), and the period of the Baxter polynomial -/

/-- The difference of V in (5.3), at the heights π + y ∓ σπd ∓ a and at the heights φ_D + y ± (D-1)a. -/
theorem VP_diff (μ : Measure Cyl) (j : ℕ) (x y : ℝ) :
    VP μ (y - (row α j).σ * π * (row α j).d - π*α) x - VP μ (y + (row α j).σ * π * (row α j).d + π*α) x =
      VC μ ((phD α j + y + ((row α j).u + (row α j).v - 1) * (π*α) : ℝ) : Circ) x -
        VC μ ((phD α j + y - ((row α j).u + (row α j).v - 1) * (π*α) : ℝ) : Circ) x := by
  obtain ⟨m, hm⟩ := phD_int α j
  have h1 := VP_per μ (s := y + (row α j).σ * π * (row α j).d + π*α)
    (s' := phD α j + y - ((row α j).u + (row α j).v - 1) * (π*α) - π) (m - 1) (by
      have h3 : phD α j - ((row α j).u + (row α j).v) * (π * α) = 2 * (m * π) - π * (1 - (row α j).σ * (row α j).d) := by
        rw [← hm]; unfold phD; ring
      push_cast
      linear_combination h3) x
  rw [← h1]
  unfold VP
  congr 3
  · unfold phD; ring
  · ring

/-- The left side V(φ_D+y+(D-1)a, x) - V(φ_D+y-(D-1)a, x) of (5.3) for the potential of μ, D = D_j. -/
def dV (α : ℝ) (j : ℕ) (μ : Measure Cyl) (p : ℝ × ℝ) : ℝ :=
  VC μ ((phD α j + p.2 + ((row α j).u + (row α j).v - 1) * (π*α) : ℝ) : Circ) p.1 -
    VC μ ((phD α j + p.2 - ((row α j).u + (row α j).v - 1) * (π*α) : ℝ) : Circ) p.1

theorem VC_comp (μ : Measure Cyl) [IsFiniteMeasure μ] {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    Measurable fun p : ℝ × ℝ => VC μ ((f p : ℝ) : Circ) p.1 := by
  have h1 : Measurable fun p : ℝ × ℝ => ((f p : ℝ) : Circ) := (AddCircle.continuous_mk' (2*π)).measurable.comp hf
  have h2 := (VC_meas μ).comp (h1.prodMk measurable_fst)
  exact h2

theorem dV_meas (α : ℝ) (j : ℕ) (μ : Measure Cyl) [IsFiniteMeasure μ] : Measurable (dV α j μ) :=
  (VC_comp μ (f := fun p => phD α j + p.2 + ((row α j).u + (row α j).v - 1) * (π*α)) (by fun_prop)).sub
    (VC_comp μ (f := fun p => phD α j + p.2 - ((row α j).u + (row α j).v - 1) * (π*α)) (by fun_prop))

/-- If the potentials of μ_k converge almost everywhere and the limit satisfies (5.3), then the area of the points of K at which
(5.3) fails for μ_k by at least ε tends to zero. -/
theorem vol_diff {H : ℕ → ℝ → ℝ} {R : ℕ} {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : ∀ p ∈ K, |p.2| < π * (row α R).c)
    {J : ℝ → ℝ → ℝ} (hJ : ∀ p ∈ K, J p.1 p.2 = JD α H R p.1 p.2) {m : ℕ → Measure Cyl} [∀ k, IsFiniteMeasure (m k)]
    {m₀ : Measure Cyl}
    (h : ∀ᵐ p : ℝ × ℝ, Tendsto (fun k => VC (m k) ((p.2 : ℝ) : Circ) p.1) atTop (𝓝 (VC m₀ ((p.2 : ℝ) : Circ) p.1)))
    (hED : ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α R).c → ED α H (fun s => VP m₀ s p.1) R p.1 p.2 = 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => volume {p ∈ K | ε ≤ |dV α R (m k) p - J p.1 p.2|}) atTop (𝓝 0) := by
  obtain ⟨G, hG, hGm⟩ : ∃ G : ℝ × ℝ → ℝ, (∀ p, G p = JD α H R p.1 p.2) ∧ Measurable G :=
    ⟨_, fun _ => rfl, Exc.Jf_meas (Exc.XDh_meas α H R)⟩
  have e1 : ∀ k, {p ∈ K | ε ≤ |dV α R (m k) p - J p.1 p.2|} = {p ∈ K | ε ≤ |dV α R (m k) p - G p|} := fun k => by
    ext p
    refine and_congr_right fun hp => ?_
    rw [hJ p hp, hG p]
  simp only [e1]
  refine vol_zero hK (fun k => hK.measurableSet.inter
    (measurableSet_le measurable_const (continuous_abs.measurable.comp ((dV_meas α R (m k)).sub hGm)))) (fun k p hp => hp.1) ?_
  filter_upwards [hED, ae_sh (phD α R + ((row α R).u + (row α R).v - 1) * (π*α)) h,
    ae_sh (phD α R - ((row α R).u + (row α R).v - 1) * (π*α)) h] with p a1 a2 a3 hpK
  have a4 : dV α R m₀ p - G p = 0 := by
    have a5 := a1 (hKs p hpK)
    unfold ED at a5
    beta_reduce at a5
    rw [VP_diff, ← hG p] at a5
    unfold dV
    linarith
  have a5 : Tendsto (fun k => |dV α R (m k) p - G p|) atTop (𝓝 0) := by
    have a6 := ((a2.sub a3).sub_const (G p)).abs
    rw [show p.2 + (phD α R + ((row α R).u + (row α R).v - 1) * (π*α)) =
        phD α R + p.2 + ((row α R).u + (row α R).v - 1) * (π*α) by ring,
      show p.2 + (phD α R - ((row α R).u + (row α R).v - 1) * (π*α)) =
        phD α R + p.2 - ((row α R).u + (row α R).v - 1) * (π*α) by ring] at a6
    have a7 : |dV α R m₀ p - G p| = 0 := by rw [a4, abs_zero]
    rw [← a7]
    exact a6
  exact (a5.eventually (gt_mem_nhds hε)).mono fun k hk h3 => absurd h3.2 (not_le.2 hk)

theorem per_int {Q : ℂ → ℂ} (h : ∃ ς : ℂ, ς * ς = 1 ∧ ∀ w, Q (w + (2 * π : ℝ) * Complex.I) = ς * Q w) (m : ℤ) :
    ∃ ς : ℂ, ‖ς‖ = 1 ∧ ∀ w, Q (w + m * ((2 * π : ℝ) * Complex.I)) = ς * Q w := by
  obtain ⟨ς, h1, h2⟩ := h
  have h3 : ‖ς‖ = 1 := by
    have h4 : ‖ς‖ * ‖ς‖ = 1 := by rw [← norm_mul, h1, norm_one]
    nlinarith [norm_nonneg ς]
  induction m using Int.induction_on with
  | zero => exact ⟨1, norm_one, fun w => by simp⟩
  | succ i ih =>
    obtain ⟨t, h4, h5⟩ := ih
    refine ⟨ς * t, by rw [norm_mul, h3, h4, one_mul], fun w => ?_⟩
    rw [show w + (((i:ℤ) + 1 : ℤ) : ℂ) * ((2 * π : ℝ) * Complex.I) =
      (w + ((i:ℤ) : ℂ) * ((2 * π : ℝ) * Complex.I)) + (2 * π : ℝ) * Complex.I by push_cast; ring, h2, h5, mul_assoc]
  | pred i ih =>
    obtain ⟨t, h4, h5⟩ := ih
    refine ⟨ς * t, by rw [norm_mul, h3, h4, one_mul], fun w => ?_⟩
    have h6 := h2 (w + ((-(i:ℤ) - 1 : ℤ) : ℂ) * ((2 * π : ℝ) * Complex.I))
    rw [show w + ((-(i:ℤ) - 1 : ℤ) : ℂ) * ((2 * π : ℝ) * Complex.I) + (2 * π : ℝ) * Complex.I =
      w + ((-(i:ℤ) : ℤ) : ℂ) * ((2 * π : ℝ) * Complex.I) by push_cast; ring, h5] at h6
    rw [mul_assoc ς t, h6, ← mul_assoc ς ς, h1, one_mul]

end XiP

/-! ### The setting of `roots_irrational`, for a table of any length -/

section Prob
variable {Λ : ℕ∞} {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)] (hL : IsLen α Λ) (b z : ℝ) {I : ℕ → ℝ → ℝ → ℝ}
  (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
  (hI0 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → ∀ x, I j x 0 = 0)
  (hId : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0) (e : Ends)
  {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
  (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i))) {ν : ℝ}
  (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
  (h315 : LimitABp Λ α I P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
    fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α))
include hL hI hI0 hId hr hν h315

namespace XiP

/-- Events B_L have probabilities tending to zero if they are excluded along every sequence of samples whose root measures
converge weakly on the cylinder with its two ends, whose potentials converge almost everywhere, and which has the limits `PtL`. -/
theorem seq_core {B : ∀ L, Set (Ω L)}
    (hB : ∀ (φ : ℕ → ℕ) (ω : ∀ k, Ω (φ k)) (m₀ : Measure Cyl) (_ : IsFiniteMeasure m₀), StrictMono φ →
      Tendsto (fun k => sph (rootM (e.r * φ k) (cylP ∘ r (φ k) (ω k)))) atTop (𝓝 (sph m₀)) →
      m₀.map reflCyl = m₀ → m₀.real univ = ν →
      (∀ᵐ p : ℝ × ℝ, Tendsto (fun k => VC (rootM (e.r * φ k) (cylP ∘ r (φ k) (ω k))) ((p.2 : ℝ) : Circ) p.1) atTop
        (𝓝 (VC m₀ ((p.2 : ℝ) : Circ) p.1))) →
      (∀ᵐ p : ℝ × ℝ, PtL α (hE Λ α b z) Λ (fun s => VP m₀ s p.1) p.1 p.2 (fun k => ((e.r * φ k : ℕ) : ℝ))
        (fun k => κplane (e.r * φ k) (r (φ k) (ω k)))
        (fun k l => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (φ k) l (wL (p.1, π + p.2)))
        (fun k l => Qplane (r (φ k) (ω k)) (wL (p.1, π + p.2) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I))) →
      ∃ k, ω k ∉ B (φ k)) : Tendsto (fun L => P L (B L)) atTop (𝓝 0) := by
  refine prob_plane (α := α) (H := hE Λ α b z) P hL
    (fun j h1 h2 x y hy => prim_unique (eq_prim hL b z hI hI0 hId) (eq_prim_J hL b z) h1 h2 x hy)
    (N := fun L => ((e.r * L : ℕ) : ℝ)) (tendsto_natCast_atTop_atTop.comp e.tendsto_rL)
    (e := fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L)
    (k := fun _ => Edge.fac Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) e) (fun L => Edge.edgeP e (π*α) L)
    (fun l => Edge.lim e α l) (fun i => (Edge.fac_ae e _ i).mono fun p hp => ⟨fun _ => hp, edge_fixed e.tendsto_rL _⟩)
    (Q := fun L ω => Qplane (r L ω)) (Vr := fun L ω x u => VC (rootM (e.r * L) (cylP ∘ r L ω)) ((u : ℝ) : Circ) x)
    (κr := fun L ω => κplane (e.r * L) (r L ω))
    (fun L ω => (ae_not_rootP (r L ω)).mono fun p hp => Qplane_lg_wL (e.r * L) (r L ω) hp)
    (fun L ω => Qplane_per (r L ω)) h315 (mass := fun L ω => (n L ω : ℝ) / (e.r * L : ℕ)) hν (ι := Empty)
    (aux := fun i _ _ => i.elim) (fun i => i.elim) (fun i => i.elim) (fun φ ω hφ hm _ => ?_)
  let m : ℕ → Measure Cyl := fun k => rootM (e.r * φ k) (cylP ∘ r (φ k) (ω k))
  have hfin : ∀ k, IsFiniteMeasure (m k) := fun k => inferInstance
  have h1 : ∀ k, (m k).map reflCyl = m k := fun k => by
    obtain ⟨σ, hσ⟩ := hr (φ k) (ω k)
    exact rootM_refl _ _ hσ
  have h2 : Tendsto (fun k => (m k).real univ) atTop (𝓝 ν) := hm.congr fun k => (rootM_univ _ _).symm
  obtain ⟨ψ, m₀, hm₀, hψ, h3, h4, h5, h6⟩ := comp_plane h1 h2
  exact ⟨ψ, fun x u => VC m₀ ((u : ℝ) : Circ) x, hψ, ae_cover h6, fun h7 =>
    hB (fun k => φ (ψ k)) (fun k => ω (ψ k)) m₀ hm₀ (hφ.comp hψ) h3 h4 h5 (ae_cover h6) h7⟩

/-- The gaps of the two children are positive at almost every point, in every row of the table. -/
theorem gap_ae {R : ℕ} (hR : 1 ≤ R) (hΛ : (R:ℕ∞) ≤ Λ) : Gap α (hE Λ α b z) R := by
  by_contra h0
  have hpos := eq_pos hL b z
  have h1 := seq_core P hL b z hI hI0 hId e r hr hν h315 (B := fun L => univ) fun φ ω m₀ hm₀ _ _ _ _ _ h7 =>
    absurd (Gap_all hL (eqComp hL b z) (eq_reg hL b z) (fun j h1 h2 => ae_of_all _ fun x => (hpos j h1 h2.le x).1)
      (fun j h1 h2 => ae_of_all _ fun x => (hpos j h1 h2.le x).2) (V := fun x s => VP m₀ s x)
      (h7.mono fun p hp => ⟨_, _, _, _, hp⟩) R hR hΛ) h0
  simp only [measure_univ] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-- (5.3) for the limit potential of a sequence of samples with the limits `PtL`, for infinite and for finite tables. -/
theorem ED_ae {R : ℕ} (hR : 1 ≤ R) (hΛ : (R:ℕ∞) ≤ Λ) (φ : ℕ → ℕ) (ω : ∀ k, Ω (φ k)) (m₀ : Measure Cyl) [IsFiniteMeasure m₀]
    (h : ∀ᵐ p : ℝ × ℝ, PtL α (hE Λ α b z) Λ (fun s => VP m₀ s p.1) p.1 p.2 (fun k => ((e.r * φ k : ℕ) : ℝ))
      (fun k => κplane (e.r * φ k) (r (φ k) (ω k)))
      (fun k l => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (φ k) l (wL (p.1, π + p.2)))
      (fun k l => Qplane (r (φ k) (ω k)) (wL (p.1, π + p.2) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I))) :
    ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α R).c → ED α (hE Λ α b z) (fun s => VP m₀ s p.1) R p.1 p.2 = 0 := by
  have hpos := eq_pos hL b z
  induction Λ using ENat.recTopCoe with
  | top =>
    exact ED_zero hL (eqComp hL b z) (eq_reg hL b z) (fun r h1 => ae_of_all _ fun x => (hpos r h1 le_top x).1)
      (fun r h1 => ae_of_all _ fun x => (hpos r h1 le_top x).2) (V := fun x s => VP m₀ s x)
      (h.mono fun p hp => ⟨_, _, _, _, hp⟩) (fun x s j => VP_per m₀ j rfl x) (VC_meas₂ m₀) R hR
  | coe J =>
    have hJ := hL.complete
    obtain ⟨-, p₀, hp₀, -⟩ := hJ.rational
    choose ς h1 h2 using fun k => per_int (Qplane_per (r (φ k) (ω k))) p₀
    have hs : (((row α J).u + (row α J).v : ℕ) : ℝ) ≠ 0 := by
      have := (hJ.inv J le_rfl).v_pos
      exact_mod_cast (by omega : (row α J).u + (row α J).v ≠ 0)
    have h3 : α * (((row α J).u + (row α J).v : ℕ) : ℝ) = p₀ := (eq_div_iff hs).1 hp₀
    have hRJ : R ≤ J := by exact_mod_cast hΛ
    have h4 := congrArg (fun u : ℝ => (u : ℂ) * (2 * π * Complex.I)) h3
    refine (E_zero_rational hJ (eqComp hL b z) (eq_reg hL b z)
      (fun r h1 h2 => ae_of_all _ fun x => (hpos r h1 (by exact_mod_cast h2) x).1)
      (fun r h1 h2 => ae_of_all _ fun x => (hpos r h1 (by exact_mod_cast h2.le) x).2) (V := fun x s => VP m₀ s x)
      (fun x s j => VP_per m₀ j rfl x)
      (h.mono fun p hp => ⟨_, _, _, _, ς, hp, fun k => ⟨h1 k, ?_, ?_⟩⟩) (J - R) R hR (by omega)).1
    all_goals
      rw [← h2]
      congr 1
      push_cast at h4 ⊢
      linear_combination h4

end XiP
open XiP

/-- The rate is positive at almost every point of the strip |y| < πc_R. -/
theorem rate_pos {R : ℕ} (hR : 1 ≤ R) (hΛ : (R:ℕ∞) ≤ Λ) :
    ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α R).c → 0 < rate α (hE Λ α b z) R p := by
  filter_upwards [ae_ne_zero, ae_abs (gap_ae P hL b z hI hI0 hId e r hr hν h315 hR hΛ)] with p a0 a1 hp
  obtain ⟨g1, g2⟩ := a1 ⟨abs_pos.2 a0, hp⟩
  unfold rate
  refine lt_min ?_ ?_
  · by_cases hu : (row α R).u = 1
    · rw [ite_eq_left hu]; exact one_pos
    · rw [ite_eq_right hu]; exact g1 hu
  · by_cases hv : (row α R).v = 1
    · rw [ite_eq_left hv]; exact one_pos
    · rw [ite_eq_right hv]; exact g2 hv

/-- **Lemma 5.1 in probability**: for a compact subset K of the strip |y| < πc_R, the mean over the samples of the area of the
points of K at which a denominator of ξ, a_L, a_R vanishes or |ξ| + |a_L| + |a_R| ≥ e^{-rL(rate - ε)} tends to zero. -/
theorem xi_small {R : ℕ} (hR : 1 ≤ R) (hΛ : (R:ℕ∞) ≤ Λ) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKs : ∀ p ∈ K, |p.2| < π * (row α R).c) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => ∫⁻ ω, volume {p ∈ K | xiDen (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) α R p = 0 ∨
      Real.exp (-((e.r * L : ℕ) : ℝ) * (rate α (hE Λ α b z) R p - ε)) ≤
        xiSum (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) α R p} ∂P L) atTop (𝓝 0) := by
  refine mean_zero P hK.measure_lt_top.ne (fun L ω => measure_mono fun p hp => hp.1) fun δ hδ => ?_
  refine seq_core P hL b z hI hI0 hId e r hr hν h315 fun φ ω m₀ hm₀ _ _ _ _ _ h7 => ?_
  have h1 := xi_ae (V := fun x s => VP m₀ s x) hL (fun k => Edge.edgeP e (π*α) (φ k)) (fun k => Qplane_per (r (φ k) (ω k)))
    hR hΛ (fun j h1 h2 => gap_ae P hL b z hI hI0 hId e r hr hν h315 h1 (le_trans (by exact_mod_cast h2) hΛ)) h7 hε
  have h2 := vol_zero hK (S := fun k => {p ∈ K | xiDen (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (φ k))
        (Qplane (r (φ k) (ω k))) α R p = 0 ∨ Real.exp (-((e.r * φ k : ℕ) : ℝ) * (rate α (hE Λ α b z) R p - ε)) ≤
      xiSum (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (φ k)) (Qplane (r (φ k) (ω k))) α R p})
    (fun k => hK.measurableSet.inter (((xiDen_meas (h_meas e _ _) (Qplane_meas _) α R) (measurableSet_singleton 0)).union (measurableSet_le
      (Real.measurable_exp.comp (((rate_meas α (hE Λ α b z) R).sub measurable_const).const_mul _))
      (xiSum_meas (h_meas e _ _) (Qplane_meas _) α R))))
    (fun k p hp => hp.1) (h1.mono fun p hp hpK => (hp (hKs p hpK)).mono fun k hk h3 =>
      h3.2.elim (fun h4 => hk.1 h4) fun h4 => absurd h4 (not_le.2 hk.2))
  obtain ⟨k, hk⟩ := (h2.eventually (gt_mem_nhds hδ)).exists
  exact ⟨k, fun h3 => absurd h3 (not_le.2 hk)⟩

/-- **Lemma 5.1**: for a compact subset K of the strip |y| < πc_R and δ > 0 there is γ > 0 such that, for large L, the mean over
the samples of the area of the points of K at which a denominator vanishes or |ξ| + |a_L| + |a_R| ≥ e^{-γrL} is at most δ. -/
theorem xi_exp {R : ℕ} (hR : 1 ≤ R) (hΛ : (R:ℕ∞) ≤ Λ) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKs : ∀ p ∈ K, |p.2| < π * (row α R).c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ L in atTop, ∫⁻ ω, volume {p ∈ K |
      xiDen (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) α R p = 0 ∨
      Real.exp (-(γ * ((e.r * L : ℕ) : ℝ))) ≤
        xiSum (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) α R p} ∂P L ≤ ENNReal.ofReal δ := by
  have hδ2 : 0 < ENNReal.ofReal (δ/2) := ENNReal.ofReal_pos.2 (by linarith)
  have h1 := vol_zero hK (S := fun n : ℕ => {p ∈ K | rate α (hE Λ α b z) R p ≤ 2 * (1/((n:ℝ)+1))})
    (fun n => hK.measurableSet.inter (measurableSet_le (rate_meas α (hE Λ α b z) R) measurable_const)) (fun n p hp => hp.1)
    ((rate_pos P hL b z hI hI0 hId e r hr hν h315 hR hΛ).mono fun p hp hpK => by
      have h2 : 0 < rate α (hE Λ α b z) R p / 2 := half_pos (hp (hKs p hpK))
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds h2)] with n hn h3
      exact absurd h3.2 (not_le.2 (by linarith)))
  obtain ⟨m, hm⟩ := (h1.eventually (gt_mem_nhds hδ2)).exists
  have hγ : 0 < 1/((m:ℝ)+1) := by positivity
  refine ⟨1/((m:ℝ)+1), hγ, ?_⟩
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (xi_small P hL b z hI hI0 hId e r hr hν h315 hR hΛ hK hKs hγ) _ hδ2] with L hL'
  generalize 1/((m:ℝ)+1) = γ at *
  calc _ ≤ ∫⁻ ω, (volume {p ∈ K | rate α (hE Λ α b z) R p ≤ 2 * γ} +
        volume {p ∈ K | xiDen (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) α R p = 0 ∨
          Real.exp (-((e.r * L : ℕ) : ℝ) * (rate α (hE Λ α b z) R p - γ)) ≤
          xiSum (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) α R p}) ∂P L := by
        refine lintegral_mono fun ω => (measure_mono fun p hp => ?_).trans (measure_union_le _ _)
        by_cases h2 : rate α (hE Λ α b z) R p ≤ 2 * γ
        · exact Or.inl ⟨hp.1, h2⟩
        · refine Or.inr ⟨hp.1, hp.2.imp id fun h4 => le_trans (Real.exp_le_exp.2 ?_) h4⟩
          have h3 : (0:ℝ) ≤ ((e.r * L : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith [mul_nonneg h3 (by linarith : 0 ≤ rate α (hE Λ α b z) R p - 2 * γ)]
    _ ≤ ENNReal.ofReal (δ/2) + ENNReal.ofReal (δ/2) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        exact add_le_add hm.le hL'
    _ = ENNReal.ofReal δ := by rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]

/-- **(5.3) in probability**, for irrational α (Λ = ⊤) and for α = p/s (Λ = J): if V_L is the potential of the measure
μ_L = (rL)⁻¹ Σ_i δ_{w_i} of the roots, D = D_R, a = πα and K is a compact subset of the strip |y| < πc_R, the mean over the
samples of the area of the points of K with |V_L(φ_D+y+(D-1)a, x) - V_L(φ_D+y-(D-1)a, x) - I_D(x,y)| ≥ ε tends to zero. -/
theorem diff_prob {R : ℕ} (hR : 1 ≤ R) (hΛ : (R:ℕ∞) ≤ Λ) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKs : ∀ p ∈ K, |p.2| < π * (row α R).c) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => ∫⁻ ω, volume {p ∈ K | ε ≤
      |VC (rootM (e.r * L) (cylP ∘ r L ω)) ((phD α R + p.2 + ((row α R).u + (row α R).v - 1) * (π*α) : ℝ) : Circ) p.1 -
        VC (rootM (e.r * L) (cylP ∘ r L ω)) ((phD α R + p.2 - ((row α R).u + (row α R).v - 1) * (π*α) : ℝ) : Circ) p.1 -
        I R p.1 p.2|} ∂P L) atTop (𝓝 0) := by
  refine mean_zero P hK.measure_lt_top.ne (fun L ω => measure_mono fun p hp => hp.1) fun δ hδ => ?_
  refine seq_core P hL b z hI hI0 hId e r hr hν h315 fun φ ω m₀ hm₀ _ _ _ _ h6 h7 => ?_
  have h1 := vol_diff (J := I R) hK hKs
    (fun p hp => prim_unique (eq_prim hL b z hI hI0 hId) (eq_prim_J hL b z) hR hΛ p.1 (hKs p hp)) h6
    (ED_ae P hL b z hI hI0 hId e r hr hν h315 hR hΛ φ ω m₀ h7) hε
  obtain ⟨k, hk⟩ := (h1.eventually (gt_mem_nhds hδ)).exists
  exact ⟨k, fun h3 => absurd h3 (not_le.2 hk)⟩

end Prob

#print axioms XiP.xi_ae
#print axioms XiP.seq_core
#print axioms XiP.gap_ae
#print axioms XiP.ED_ae
#print axioms rate_pos
#print axioms xi_small
#print axioms xi_exp
#print axioms diff_prob
end XXZ.AnnalsGibbs.TBA.Ang
end
