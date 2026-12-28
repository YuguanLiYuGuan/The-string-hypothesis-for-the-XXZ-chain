import AnnalsGibbs.ClaudeTBAClo

/-!
(5.3) from (3.15) with the signs of [a_L] and [a_R] as a premise (09_segments.tex:143-167), Δ = cos πα.

The premise `hG` says that the two gaps lim -[a_L], lim -[a_R] of every row are positive at almost every point (`Ang.Gap`).
Section 5.1 of the text obtains it from Proposition 3.2 and the branch ξ → 0 of Lemma 5.1; for the finite chains this is
`gap_path`.  The library proves the same statement from the positivity of the densities (`Ang.Gap_all`); the proofs below repeat
those of `Ang.kids_ae`, `Ang.ED_zero`, `Seg.E_zero_rational` with the premise instead of this step.

* `kids_gap`: one of the two children of a segment has [Z] = 0, the left one if [Z] ≥ 0, the right one if [Z] ≤ 0.
* `last_zero_gap`: at a rational angle [Z] = 0 for the period from the closest edge, if |C_*/h_0| is exponentially small.
* `zero_of_gaps`: at a rational angle [Z] = 0 at the lengths D_r of all rows, by descent from the period.

At an irrational angle (5.3) follows from the same premise by the count of the exceptional segments under translation
(09_segments.tex:150-167), `Ang.ED_count`; see `diff_path` and the module `CountPath`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Original
open Axis Lim Plane Smooth Ang Seg

variable {α : ℝ} {Λ : ℕ∞} {H : ℕ → ℝ → ℝ} {V : ℝ → ℝ → ℝ}

/-- At almost every (x,y) with y ≠ 0, |y| < πc_r, one of the limits [Z] of the two children of the segment of length D_r is zero,
the left one if [Z] ≥ 0 for the segment, the right one if [Z] ≤ 0. -/
theorem kids_gap (hL : IsLen α Λ) (hG : ∀ R : ℕ, 1 ≤ R → (R:ℕ∞) ≤ Λ → Gap α H R)
    (h : ∀ᵐ p : ℝ × ℝ, ∃ (N κ : ℕ → ℝ) (e q : ℕ → ℕ → ℂ), PtL α H Λ (V p.1) p.1 p.2 N κ e q)
    (hVp : ∀ x s (m : ℤ), V x (s + m * (2*π)) = V x s) {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ) :
    ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 → |p.2| < π * (row α r).c →
      (0 < (row α r).σ * p.2 →
        (0 ≤ ED α H (V p.1) r p.1 p.2 → EU α H (V p.1) r p.1 (p.2 - (row α r).σ * π * (row α r).c) = 0) ∧
        (ED α H (V p.1) r p.1 p.2 ≤ 0 → EV α H (V p.1) r p.1 (p.2 - (row α r).σ * π * (row α r).A) = 0)) ∧
      ((row α r).σ * p.2 < 0 →
        (0 ≤ ED α H (V p.1) r p.1 p.2 → EV α H (V p.1) r p.1 (p.2 + (row α r).σ * π * (row α r).A) = 0) ∧
        (ED α H (V p.1) r p.1 p.2 ≤ 0 → EU α H (V p.1) r p.1 (p.2 + (row α r).σ * π * (row α r).c) = 0)) := by
  have h3 := Pos_ae (α := α) (H := H) (R := r+1) fun r' h4 h5 => hG r' h4
    (le_trans (by exact_mod_cast Nat.lt_succ_iff.1 h5) h2)
  filter_upwards [ae_sh ((row α r).σ * π * (row α r).d) h3,
    ae_sh ((row α r).σ * π * (row α r).d) h] with p a1 a2 hp0 hp
  obtain ⟨N, κ, e, q, a3⟩ := a2
  exact gaps_E hL a3 h1 h2 a1 hp0 hp rfl (hVp p.1)

section Last
variable {J : ℕ} (hJ : Complete α J) (hG : ∀ R : ℕ, 1 ≤ R → (R:ℕ∞) ≤ (J:ℕ∞) → Gap α H R)
  (hVp : ∀ x s (m : ℤ), V x (s + m * (2*π)) = V x s)
include hJ hG hVp

/-- **The full period at a rational angle** (09_segments.tex:143-146): [Z] = 0 for the D_J edges from the closest edge.  `hC`: the
exponent of C_* is smaller than that of h_0 (Proposition 3.2). -/
theorem last_zero_gap (hC : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 → |p.2| < π * (row α J).c → gaD α H J p.1 |p.2| < Th p.1 |p.2|)
    (h : ∀ᵐ p : ℝ × ℝ, ∃ (N κ : ℕ → ℝ) (e q : ℕ → ℕ → ℂ) (ς : ℕ → ℂ), PtL α H J (V p.1) p.1 p.2 N κ e q ∧
      ∀ L, ‖ς L‖ = 1 ∧ q L ((row α J).u + (row α J).v) = ς L * q L 0 ∧ q L ((row α J).u + (row α J).v + 1) = ς L * q L 1) :
    ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α J).c → ED α H (V p.1) J p.1 p.2 = 0 := by
  have hP : ∀ᵐ p : ℝ × ℝ, Ang.Pos α H (J+1) p.1 p.2 :=
    Pos_ae fun r h1 h2 => hG r h1 (by exact_mod_cast Nat.lt_succ_iff.1 h2)
  filter_upwards [h, hP, hC, ae_ne_zero] with p a1 a2 a3 a4 hp
  obtain ⟨N, κ, e, q, ς, b1, b2⟩ := a1
  exact (last_point hJ b1 b2 a2 (hVp p.1) a4 hp).2 (a3 a4 hp)

variable (h : ∀ᵐ p : ℝ × ℝ, ∃ (N κ : ℕ → ℝ) (e q : ℕ → ℕ → ℂ), PtL α H J (V p.1) p.1 p.2 N κ e q)
include h

/-- If [Z] = 0 at the length D_r then [Z] = 0 at its children. -/
theorem kids_zero_gap {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ J)
    (hD : ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).c → ED α H (V p.1) r p.1 p.2 = 0) :
    (∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).c → EU α H (V p.1) r p.1 p.2 = 0) ∧
    ∀ᵐ p : ℝ × ℝ, π * (row α r).d < |p.2| → |p.2| < π * (row α r).A → EV α H (V p.1) r p.1 p.2 = 0 := by
  have hL := hJ.isLen
  obtain ⟨hc, hd, hA, -⟩ := row_data hL h1 (by exact_mod_cast h2)
  have hA' : π * (row α r).A = π * (row α r).c + π * (row α r).d := by rw [hA, mul_add]
  have hdp := mul_nonneg Real.pi_pos.le hd
  have k := kids_gap hL hG h hVp h1 (by exact_mod_cast h2)
  have k' : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 → |p.2| < π * (row α r).c →
      (0 < (row α r).σ * p.2 → EU α H (V p.1) r p.1 (p.2 - (row α r).σ * π * (row α r).c) = 0 ∧
        EV α H (V p.1) r p.1 (p.2 - (row α r).σ * π * (row α r).A) = 0) ∧
      ((row α r).σ * p.2 < 0 → EV α H (V p.1) r p.1 (p.2 + (row α r).σ * π * (row α r).A) = 0 ∧
        EU α H (V p.1) r p.1 (p.2 + (row α r).σ * π * (row α r).c) = 0) := by
    filter_upwards [k, hD] with p a1 a2 hp0 hp
    obtain ⟨b1, b2⟩ := a1 hp0 hp
    have b3 := a2 hp
    exact ⟨fun h => ⟨(b1 h).1 b3.ge, (b1 h).2 b3.le⟩, fun h => ⟨(b2 h).1 b3.ge, (b2 h).2 b3.le⟩⟩
  have hσ := sg_cases α r
  constructor
  · filter_upwards [ae_sh ((row α r).σ * π * (row α r).c) k', ae_sh (-((row α r).σ * π * (row α r).c)) k',
      ae_ne_zero] with p a1 a2 a0 hp
    rw [abs_lt] at hp
    rcases lt_or_gt_of_ne a0 with g | g
    · rcases hσ with e | e
      · have h3 := ((a1 (by rw [e]; linarith) (by rw [e, abs_lt]; constructor <;> linarith)).1 (by rw [e]; linarith)).1
        rwa [add_sub_cancel_right] at h3
      · have h3 := ((a2 (by rw [e]; linarith) (by rw [e, abs_lt]; constructor <;> linarith)).2 (by rw [e]; linarith)).2
        rwa [neg_add_cancel_right] at h3
    · rcases hσ with e | e
      · have h3 := ((a2 (by rw [e]; linarith) (by rw [e, abs_lt]; constructor <;> linarith)).2 (by rw [e]; linarith)).2
        rwa [neg_add_cancel_right] at h3
      · have h3 := ((a1 (by rw [e]; linarith) (by rw [e, abs_lt]; constructor <;> linarith)).1 (by rw [e]; linarith)).1
        rwa [add_sub_cancel_right] at h3
  · filter_upwards [ae_sh ((row α r).σ * π * (row α r).A) k', ae_sh (-((row α r).σ * π * (row α r).A)) k',
      ae_ne_zero] with p a1 a2 a0 hp1 hp
    rcases lt_or_gt_of_ne a0 with g | g
    · rw [abs_of_neg g] at hp1 hp
      rcases hσ with e | e
      · have h3 := ((a1 (by rw [e]; linarith) (by rw [e, abs_lt]; constructor <;> linarith)).1 (by rw [e]; linarith)).2
        rwa [add_sub_cancel_right] at h3
      · have h3 := ((a2 (by rw [e]; linarith) (by rw [e, abs_lt]; constructor <;> linarith)).2 (by rw [e]; linarith)).1
        rwa [neg_add_cancel_right] at h3
    · rw [abs_of_pos g] at hp1 hp
      rcases hσ with e | e
      · have h3 := ((a2 (by rw [e]; linarith) (by rw [e, abs_lt]; constructor <;> linarith)).2 (by rw [e]; linarith)).1
        rwa [neg_add_cancel_right] at h3
      · have h3 := ((a1 (by rw [e]; linarith) (by rw [e, abs_lt]; constructor <;> linarith)).1 (by rw [e]; linarith)).2
        rwa [add_sub_cancel_right] at h3

/-- **The descent from the period** (09_segments.tex:146-149): [Z] = 0 at the lengths D_r, u_r and v_r of every row. -/
theorem zero_rational_gap (hE : ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α J).c → ED α H (V p.1) J p.1 p.2 = 0) :
    ∀ n r : ℕ, 1 ≤ r → r + n = J →
    (∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).c → ED α H (V p.1) r p.1 p.2 = 0) ∧
    (∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).c → EU α H (V p.1) r p.1 p.2 = 0) ∧
    ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).A → EV α H (V p.1) r p.1 p.2 = 0 := by
  have hn : ∀ c : ℝ, ∀ᵐ p : ℝ × ℝ, |p.2| ≠ c := fun c => by
    filter_upwards [ae_sh (-c) ae_ne_zero, ae_sh c ae_ne_zero] with p a1 a2 h3
    rcases abs_choice p.2 with e | e <;> rw [e] at h3
    · exact a1 (by linarith)
    · exact a2 (by linarith)
  have close : ∀ r : ℕ, 1 ≤ r → r ≤ J → (∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).c → ED α H (V p.1) r p.1 p.2 = 0) →
      (∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).d → EV α H (V p.1) r p.1 p.2 = 0) →
      (∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).c → ED α H (V p.1) r p.1 p.2 = 0) ∧
      (∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).c → EU α H (V p.1) r p.1 p.2 = 0) ∧
      ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).A → EV α H (V p.1) r p.1 p.2 = 0 := fun r h1 h2 hD hV => by
    obtain ⟨b1, b2⟩ := kids_zero_gap hJ hG hVp h h1 h2 hD
    refine ⟨hD, b1, ?_⟩
    filter_upwards [b2, hV, hn (π * (row α r).d)] with p c1 c2 c3 hp
    rcases lt_or_gt_of_ne c3 with g | g
    · exact c2 g
    · exact c1 g hp
  intro n
  induction n with
  | zero =>
    intro r h1 h2
    obtain rfl : r = J := h2
    refine close r h1 le_rfl hE (ae_of_all _ fun p hp => ?_)
    rw [hJ.d_last, mul_zero] at hp
    exact absurd hp (not_lt.2 (abs_nonneg _))
  | succ n ih =>
    intro r h1 h2
    obtain ⟨c1, c2, c3⟩ := ih (r+1) (by omega) (by omega)
    by_cases hs : (row α r).d < (row α r).c
    · have hx := fun V => nxt_sw (H := H) (V := V) h1 hs
      obtain ⟨-, -, r3, r4, -⟩ := (hx fun _ => 0).1
      rw [r4] at c2; rw [r3] at c3
      refine close r h1 (by omega) ?_ ?_
      · filter_upwards [c3] with p g hp
        rw [← (hx (V p.1)).2.2.2.2.2]; exact g hp
      · filter_upwards [c2] with p g hp
        rw [← (hx (V p.1)).2.2.2.2.1]; exact g hp
    · have hx := fun V => nxt_not (H := H) (V := V) h1 hs
      obtain ⟨-, -, r3, r4, -⟩ := (hx fun _ => 0).1
      rw [r4] at c2; rw [r3] at c3
      refine close r h1 (by omega) ?_ ?_
      · filter_upwards [c2] with p g hp
        rw [← (hx (V p.1)).2.2.2.2.1]; exact g hp
      · filter_upwards [c3] with p g hp
        rw [← (hx (V p.1)).2.2.2.2.2]; exact g hp
end Last

/-- **(5.3) in all rows from the signs of [a_L], [a_R] at a rational angle** (09_segments.tex:143-149), J the number of rows.
`hC`: Proposition 3.2 for C_* at the last row; `h`: the limits (3.15) at almost every point, for functions Q with
Q(w+2πip₀) = ςQ(w), |ς| = 1. -/
theorem zero_of_gaps {J : ℕ} (hJ : Complete α J) (hG : ∀ R : ℕ, 1 ≤ R → (R:ℕ∞) ≤ (J:ℕ∞) → Gap α H R)
    (hC : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 → |p.2| < π * (row α J).c → gaD α H J p.1 |p.2| < Th p.1 |p.2|)
    (hVp : ∀ x s (m : ℤ), V x (s + m * (2*π)) = V x s)
    (h : ∀ᵐ p : ℝ × ℝ, ∃ (N κ : ℕ → ℝ) (e q : ℕ → ℕ → ℂ), PtL α H J (V p.1) p.1 p.2 N κ e q ∧
      ∀ (s : ℕ) (p₀ : ℤ), α * s = p₀ → ∃ ς : ℕ → ℂ, ∀ L, ‖ς L‖ = 1 ∧ q L s = ς L * q L 0 ∧ q L (s+1) = ς L * q L 1)
    {R : ℕ} (hR : 1 ≤ R) (hR2 : R ≤ J) :
    ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α R).c → ED α H (V p.1) R p.1 p.2 = 0 := by
  have h' : ∀ᵐ p : ℝ × ℝ, ∃ (N κ : ℕ → ℝ) (e q : ℕ → ℕ → ℂ), PtL α H J (V p.1) p.1 p.2 N κ e q :=
    h.mono fun _ ⟨N, κ, e, q, hp, _⟩ => ⟨N, κ, e, q, hp⟩
  obtain ⟨-, p₀, hp₀, -⟩ := hJ.rational
  have hs : (((row α J).u + (row α J).v : ℕ) : ℝ) ≠ 0 := by
    have := (hJ.inv J le_rfl).v_pos
    exact_mod_cast (by omega : (row α J).u + (row α J).v ≠ 0)
  have h3 : α * (((row α J).u + (row α J).v : ℕ) : ℝ) = p₀ := (eq_div_iff hs).1 hp₀
  have hE := last_zero_gap hJ hG hVp hC (h.mono fun p ⟨N, κ, e, q, h4, h5⟩ => by
    obtain ⟨ς, h6⟩ := h5 _ _ h3
    exact ⟨N, κ, e, q, ς, h4, h6⟩)
  exact (zero_rational_gap hJ hG hVp h' hE (J - R) R hR (by omega)).1

#print axioms kids_gap
#print axioms last_zero_gap
#print axioms zero_of_gaps

end XXZ.AnnalsGibbs.TBA.Original
