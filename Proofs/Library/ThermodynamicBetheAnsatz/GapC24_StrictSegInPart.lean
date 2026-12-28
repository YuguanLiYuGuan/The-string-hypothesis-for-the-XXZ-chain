import AnnalsGibbs.ClaudeTBAOrdE

/-!
Exceptional segments inside a strict outer segment (09_segments.tex:150-155, 163).

A segment is exceptional if |Z_ij - 1| + |W_ij - 1| exceeds a threshold, e^{-√L} in the paper.  Suppose that at every strict
segment inside a strict outer segment the quantities ξ, a_L, a_R of (5.4) at the interior maximum are at most ε in modulus.  Since
Z_ij W_ij = p_ij is close to one, |Z_ij| ≥ 1/2 or |W_ij| ≥ 1/2.  By (5.4) the first excludes exceptions in the entire left
subdivision and the second in the right one.

Main results, for arbitrary nonzero h_l and Q_l.
- `Ests.excl_left`, `Ests.excl_right`: no exceptions in the left resp. right part.
- `Ests.nested`: the exceptional strict segments are nested.
- `Ests.card_le_one`: at most one of N successive segments of the same length is strict and exceptional.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Set Finset

namespace XXZ.AnnalsGibbs.TBA.Seg

/-- |Z_ij - 1| + |W_ij - 1|. -/
def dev (h Q : ℕ → ℂ) (i j : ℕ) : ℝ := ‖Zl h Q i j - 1‖ + ‖Wr h Q i j - 1‖

/-- The bound ε for |ξ|, |a_L|, |a_R| of (5.4) at the split k of (i,j), whose denominators and A_ij, B_ij do not vanish. -/
structure Est (h Q : ℕ → ℂ) (ε : ℝ) (i k j : ℕ) : Prop where
  A : Fu h Q i j ≠ 0
  B : Fu h Q (i+1) (j+1) ≠ 0
  B1 : Fu h Q (i+1) (k+1) ≠ 0
  A2 : Fu h Q k j ≠ 0
  x : ‖xi h Q i k j‖ ≤ ε
  l : ‖aL h Q i k j‖ ≤ ε
  r : ‖aR h Q i k j‖ ≤ ε

/-- At every strict segment of length at least two inside [I,J] there is an interior maximum, and the estimates hold there. -/
def Ests (H : ℕ → ℝ) (h Q : ℕ → ℂ) (ε : ℝ) (I J : ℕ) : Prop :=
  ∀ i j, I ≤ i → j ≤ J → StrictSeg H i j → i + 1 < j → ∃ k, MaxAt H i k j ∧ Est h Q ε i k j

variable {H : ℕ → ℝ} {h Q : ℕ → ℂ} {ε : ℝ} {i k j I J : ℕ}

theorem dev_nonneg (h Q : ℕ → ℂ) (i j : ℕ) : 0 ≤ dev h Q i j := add_nonneg (norm_nonneg _) (norm_nonneg _)

/-- A segment of length one has Z = W = 1. -/
theorem dev_one (hQ : ∀ l, Q l ≠ 0) (hh : ∀ l, h l ≠ 0) (i : ℕ) : dev h Q i (i+1) = 0 := by
  unfold dev Zl Wr
  rw [Fu_succ hQ, Fu_succ hQ, div_self (mul_ne_zero (hh _) (hQ _)), div_self (mul_ne_zero (hh _) (hQ _))]
  simp

/-- |Z_ij - 1| + |W_ij - 1| ≤ 1/2 implies |Z_ij| ≥ 1/2 and |W_ij| ≥ 1/2. -/
theorem half_of_dev (hd : dev h Q i j ≤ 1/2) : 1/2 ≤ ‖Zl h Q i j‖ ∧ 1/2 ≤ ‖Wr h Q i j‖ := by
  unfold dev at hd
  have h1 := norm_sub_norm_le (1:ℂ) (1 - Zl h Q i j)
  have h2 := norm_sub_norm_le (1:ℂ) (1 - Wr h Q i j)
  rw [sub_sub_cancel, norm_one, norm_sub_rev] at h1 h2
  constructor <;> linarith [norm_nonneg (Zl h Q i j - 1), norm_nonneg (Wr h Q i j - 1)]

/-! ### One step of (5.4) -/

/-- z(1 + r) = 1 + a with |r| ≤ 4ε, |a| ≤ 4ε and ε ≤ 1/32 gives |z - 1| ≤ 10ε, and 4ε if |r| ≤ 2ε, |a| ≤ ε. -/
theorem near_quot {z r a : ℂ} (h1 : ε ≤ 1/32) (e : z * (1 + r) = 1 + a) :
    (‖r‖ ≤ 4*ε → ‖a‖ ≤ 4*ε → ‖z - 1‖ ≤ 10*ε) ∧ (‖r‖ ≤ 2*ε → ‖a‖ ≤ ε → ‖z - 1‖ ≤ 4*ε) := by
  have e1 : z - 1 = a - r - (z - 1) * r := by linear_combination e
  have h2 : ‖z - 1‖ ≤ ‖a‖ + ‖r‖ + ‖z - 1‖ * ‖r‖ := by
    have h3 := norm_sub_le (a - r) ((z - 1) * r)
    rw [← e1, norm_mul] at h3
    linarith [norm_sub_le a r]
  have h0 := norm_nonneg (z - 1)
  constructor <;> intro hr ha <;> nlinarith [mul_le_mul_of_nonneg_left hr h0, mul_le_mul_of_nonneg_left h1 h0]

section Step
variable (hQ : ∀ l, Q l ≠ 0) (hh : ∀ l, h l ≠ 0) (hik : i < k) (hkj : k < j) (e : Est h Q ε i k j) (h1 : ε ≤ 1/32)
include hQ hh hik hkj e h1

/-- p_ik and p_kj are close to one, by the second line of (5.4). -/
theorem Est.p_near : ‖p h Q i k - 1‖ ≤ 4*ε ∧ ‖p h Q k j - 1‖ ≤ 4*ε := by
  obtain ⟨-, -, g3, g4, -, -⟩ := children hQ hh hik hkj e.B1 e.A2
  have h0 : 0 ≤ ε := (norm_nonneg _).trans e.x
  have hx : ‖-xi h Q i k j‖ ≤ 2*ε := by rw [norm_neg]; linarith [e.x]
  exact ⟨(near_quot h1 (by rw [← sub_eq_add_neg]; exact g3.symm)).2 hx e.l,
    (near_quot h1 (by rw [← sub_eq_add_neg]; exact g4.symm)).2 hx e.r⟩

/-- If |Z_ij| ≥ 1/2, the left part is not exceptional. -/
theorem Est.left (hZ : 1/2 ≤ ‖Zl h Q i j‖) : dev h Q i k ≤ 14*ε := by
  obtain ⟨-, -, -, -, g5, -⟩ := children hQ hh hik hkj e.B1 e.A2
  have hr : ‖aL h Q i k j / Zl h Q i j‖ ≤ 2*ε := by
    rw [norm_div, div_le_iff₀ (by linarith)]
    nlinarith [e.l, norm_nonneg (aL h Q i k j)]
  have a1 := (near_quot h1 (g5 e.A)).2 hr e.l
  have a2 : Wr h Q i k * (1 + (Zl h Q i k - 1)) = 1 + (p h Q i k - 1) := by
    rw [← Z_mul_W hQ]; ring
  have a3 := (near_quot h1 a2).1 a1 (e.p_near hQ hh hik hkj h1).1
  unfold dev; linarith

/-- If |W_ij| ≥ 1/2, the right part is not exceptional. -/
theorem Est.right (hW : 1/2 ≤ ‖Wr h Q i j‖) : dev h Q k j ≤ 14*ε := by
  obtain ⟨-, -, -, -, -, g6⟩ := children hQ hh hik hkj e.B1 e.A2
  have hr : ‖aR h Q i k j / Wr h Q i j‖ ≤ 2*ε := by
    rw [norm_div, div_le_iff₀ (by linarith)]
    nlinarith [e.r, norm_nonneg (aR h Q i k j)]
  have a1 := (near_quot h1 (g6 e.B)).2 hr e.r
  have a2 : Zl h Q k j * (1 + (Wr h Q k j - 1)) = 1 + (p h Q k j - 1) := by
    rw [← Z_mul_W hQ]; ring
  have a3 := (near_quot h1 a2).1 a1 (e.p_near hQ hh hik hkj h1).2
  unfold dev; linarith

end Step

/-- Since Z_ij W_ij = p_ij is close to one, |Z_ij| ≥ 1/2 or |W_ij| ≥ 1/2. -/
theorem half_or (hQ : ∀ l, Q l ≠ 0) (h1 : ε ≤ 1/32) (hp : ‖p h Q i j - 1‖ ≤ 4*ε) :
    1/2 ≤ ‖Zl h Q i j‖ ∨ 1/2 ≤ ‖Wr h Q i j‖ := by
  by_contra hc
  rw [not_or, not_le, not_le] at hc
  have h2 := norm_sub_norm_le (1:ℂ) (1 - p h Q i j)
  rw [sub_sub_cancel, norm_one, norm_sub_rev, ← Z_mul_W hQ, norm_mul] at h2
  rw [← Z_mul_W hQ] at hp
  nlinarith [norm_nonneg (Zl h Q i j), norm_nonneg (Wr h Q i j)]

/-! ### Strict segments inside a strict segment -/

/-- A strict segment inside a strict segment lies on one side of the interior maximum, unless both are equal. -/
theorem StrictSeg.in_part {a b : ℕ} (hk : MaxAt H i k j) (hab : StrictSeg H a b) (ha : i ≤ a) (hb : b ≤ j)
    (hne : ¬ (a = i ∧ b = j)) : b ≤ k ∨ k ≤ a := by
  by_contra hc
  rw [not_or, not_le, not_le] at hc
  obtain ⟨h1, h2⟩ := hab.2 k hc.2 hc.1
  have h3 := hk.1
  have h4 := hk.2.1
  rcases ha.eq_or_lt with e | e
  · rcases hb.eq_or_lt with e' | e'
    · exact hne ⟨e.symm, e'⟩
    · exact lt_asymm h2 (hk.2.2 b (by omega) e' (by omega))
  · exact lt_asymm h1 (hk.2.2 a e (by omega) (by omega))

namespace Ests
variable (hQ : ∀ l, Q l ≠ 0) (hh : ∀ l, h l ≠ 0) (h1 : ε ≤ 1/32) (hE : Ests H h Q ε I J)
include hQ hh h1 hE

/-- If |Z_ij| ≥ 1/2 and |W_ij| ≥ 1/2, no smaller strict segment inside (i,j) is exceptional. -/
theorem none (h2 : I ≤ i) (h3 : j ≤ J) (hs : StrictSeg H i j) (hZ : 1/2 ≤ ‖Zl h Q i j‖) (hW : 1/2 ≤ ‖Wr h Q i j‖) {a b : ℕ}
    (hab : StrictSeg H a b) (ha : i ≤ a) (hb : b ≤ j) (hne : ¬ (a = i ∧ b = j)) : dev h Q a b ≤ 14*ε := by
  induction hn : j - i using Nat.strong_induction_on generalizing i j with
  | _ n ih =>
    have hab1 := hab.1
    obtain ⟨k, hk, e⟩ := hE i j h2 h3 hs (by omega)
    have hik := hk.1
    have hkj := hk.2.1
    rcases StrictSeg.in_part hk hab ha hb hne with h4 | h4
    · have h5 := e.left hQ hh hik hkj h1 hZ
      by_cases hab2 : a = i ∧ b = k
      · rw [hab2.1, hab2.2]; exact h5
      · obtain ⟨g1, g2⟩ := half_of_dev (h5.trans (by linarith))
        exact ih (k - i) (by omega) h2 (by omega) (hs.left hk) g1 g2 ha h4 hab2 rfl
    · have h5 := e.right hQ hh hik hkj h1 hW
      by_cases hab2 : a = k ∧ b = j
      · rw [hab2.1, hab2.2]; exact h5
      · obtain ⟨g1, g2⟩ := half_of_dev (h5.trans (by linarith))
        exact ih (j - k) (by omega) (by omega) h3 (hs.right hk) g1 g2 h4 hb hab2 rfl

/-- **|Z_ij| ≥ 1/2 excludes exceptions in the entire left subdivision** (09_segments.tex:153-154). -/
theorem excl_left (h2 : I ≤ i) (h3 : j ≤ J) (hs : StrictSeg H i j) (hk : MaxAt H i k j) (e : Est h Q ε i k j)
    (hZ : 1/2 ≤ ‖Zl h Q i j‖) {a b : ℕ} (hab : StrictSeg H a b) (ha : i ≤ a) (hb : b ≤ k) : dev h Q a b ≤ 14*ε := by
  have h5 := e.left hQ hh hk.1 hk.2.1 h1 hZ
  by_cases hab2 : a = i ∧ b = k
  · rw [hab2.1, hab2.2]; exact h5
  · obtain ⟨g1, g2⟩ := half_of_dev (h5.trans (by linarith))
    exact none hQ hh h1 hE h2 (hk.2.1.le.trans h3) (hs.left hk) g1 g2 hab ha hb hab2

/-- **|W_ij| ≥ 1/2 excludes exceptions in the entire right subdivision** (09_segments.tex:153-154). -/
theorem excl_right (h2 : I ≤ i) (h3 : j ≤ J) (hs : StrictSeg H i j) (hk : MaxAt H i k j) (e : Est h Q ε i k j)
    (hW : 1/2 ≤ ‖Wr h Q i j‖) {a b : ℕ} (hab : StrictSeg H a b) (ha : k ≤ a) (hb : b ≤ j) : dev h Q a b ≤ 14*ε := by
  have h5 := e.right hQ hh hk.1 hk.2.1 h1 hW
  by_cases hab2 : a = k ∧ b = j
  · rw [hab2.1, hab2.2]; exact h5
  · obtain ⟨g1, g2⟩ := half_of_dev (h5.trans (by linarith))
    exact none hQ hh h1 hE (h2.trans hk.1.le) h3 (hs.right hk) g1 g2 hab ha hb hab2

/-- p_ab is close to one for every smaller strict segment inside a strict segment, since it is a part of one of the splits. -/
theorem p_near (h2 : I ≤ i) (h3 : j ≤ J) (hs : StrictSeg H i j) {a b : ℕ}
    (hab : StrictSeg H a b) (ha : i ≤ a) (hb : b ≤ j) (hne : ¬ (a = i ∧ b = j)) : ‖p h Q a b - 1‖ ≤ 4*ε := by
  induction hn : j - i using Nat.strong_induction_on generalizing i j with
  | _ n ih =>
    have hab1 := hab.1
    obtain ⟨k, hk, e⟩ := hE i j h2 h3 hs (by omega)
    have hik := hk.1
    have hkj := hk.2.1
    obtain ⟨g1, g2⟩ := e.p_near hQ hh hik hkj h1
    rcases StrictSeg.in_part hk hab ha hb hne with h4 | h4
    · by_cases hab2 : a = i ∧ b = k
      · rw [hab2.1, hab2.2]; exact g1
      · exact ih (k - i) (by omega) h2 (by omega) (hs.left hk) ha h4 hab2 rfl
    · by_cases hab2 : a = k ∧ b = j
      · rw [hab2.1, hab2.2]; exact g2
      · exact ih (j - k) (by omega) (by omega) h3 (hs.right hk) h4 hb hab2 rfl

/-- **Exceptions are nested** (09_segments.tex:154-155): of two exceptional strict segments inside (i,j) one contains the
other. -/
theorem nested (h2 : I ≤ i) (h3 : j ≤ J) (hs : StrictSeg H i j) (hp : ‖p h Q i j - 1‖ ≤ 4*ε) {a b a' b' : ℕ}
    (hab : StrictSeg H a b) (ha : i ≤ a) (hb : b ≤ j) (hd : 14*ε < dev h Q a b)
    (hab' : StrictSeg H a' b') (ha' : i ≤ a') (hb' : b' ≤ j) (hd' : 14*ε < dev h Q a' b') :
    (a ≤ a' ∧ b' ≤ b) ∨ (a' ≤ a ∧ b ≤ b') := by
  induction hn : j - i using Nat.strong_induction_on generalizing i j with
  | _ n ih =>
    by_cases c1 : a = i ∧ b = j
    · exact Or.inl ⟨by omega, by omega⟩
    by_cases c2 : a' = i ∧ b' = j
    · exact Or.inr ⟨by omega, by omega⟩
    have hab1 := hab.1
    obtain ⟨k, hk, e⟩ := hE i j h2 h3 hs (by omega)
    have hik := hk.1
    have hkj := hk.2.1
    obtain ⟨g1, g2⟩ := e.p_near hQ hh hik hkj h1
    have s1 := StrictSeg.in_part hk hab ha hb c1
    have s2 := StrictSeg.in_part hk hab' ha' hb' c2
    rcases half_or hQ h1 hp with hZ | hW
    · have t1 := s1.resolve_left fun h4 => absurd (excl_left hQ hh h1 hE h2 h3 hs hk e hZ hab ha h4) (not_le.2 hd)
      have t2 := s2.resolve_left fun h4 => absurd (excl_left hQ hh h1 hE h2 h3 hs hk e hZ hab' ha' h4) (not_le.2 hd')
      exact ih (j - k) (by omega) (by omega) h3 (hs.right hk) g2 t1 hb t2 hb' rfl
    · have t1 := s1.resolve_right fun h4 => absurd (excl_right hQ hh h1 hE h2 h3 hs hk e hW hab h4 hb) (not_le.2 hd)
      have t2 := s2.resolve_right fun h4 => absurd (excl_right hQ hh h1 hE h2 h3 hs hk e hW hab' h4 hb') (not_le.2 hd')
      exact ih (k - i) (by omega) h2 (by omega) (hs.left hk) g1 ha t1 ha' t2 rfl

open Classical in
/-- **At most one exceptional segment of each length** (09_segments.tex:154-155, 163): if m, …, m+n+D-1 lies in a strict segment
(i,j) that is a smaller segment inside the strict outer segment (I,J), then at most one of the segments (m+l, m+l+D), 0 ≤ l < n,
is strict and exceptional. -/
theorem card_le_one (hO : StrictSeg H I J) (h2 : I ≤ i) (h3 : j ≤ J) (hne : ¬ (i = I ∧ j = J)) (hs : StrictSeg H i j)
    {m n D : ℕ} (hm : i ≤ m) (hn : m + n + D ≤ j + 1) {δ : ℝ} (hδ : 14*ε ≤ δ) :
    #{l ∈ Finset.range n | StrictSeg H (m+l) (m+l+D) ∧ δ < dev h Q (m+l) (m+l+D)} ≤ 1 := by
  have hp := p_near hQ hh h1 hE le_rfl le_rfl hO hs h2 h3 hne
  refine Finset.card_le_one.2 fun l hl l' hl' => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hl hl'
  obtain ⟨a1, a2, a3⟩ := hl
  obtain ⟨b1, b2, b3⟩ := hl'
  have := nested hQ hh h1 hE h2 h3 hs hp a2 (by omega) (by omega) (hδ.trans_lt a3) b2 (by omega) (by omega) (hδ.trans_lt b3)
  omega

end Ests

/-! ### Constant factors and translations -/

/-- The quantity does not change if all h_l are multiplied by c ≠ 0 and all Q_l by ς ≠ 0. -/
theorem dev_smul (h Q : ℕ → ℂ) {c ς : ℂ} (hc : c ≠ 0) (hς : ς ≠ 0) (i j : ℕ) :
    dev (fun l => c * h l) (fun l => ς * Q l) i j = dev h Q i j := by
  have hY : ∀ l, Yr (fun l => c * h l) (fun l => ς * Q l) l = c / (ς * ς) * Yr h Q l := fun l => by
    unfold Yr
    rw [mul_mul_mul_comm, mul_div_mul_comm]
  have hF : ∀ i j, Fu (fun l => c * h l) (fun l => ς * Q l) i j = c * Fu h Q i j := fun i j => by
    unfold Fu
    simp only [hY]
    rw [← Finset.mul_sum, mul_mul_mul_comm ς (Q i)]
    field_simp
  have hq : ∀ A B C D : ℂ, c * A * (ς * B) / (c * C * (ς * D)) = A * B / (C * D) := fun A B C D => by
    rw [mul_mul_mul_comm c A, mul_mul_mul_comm c C, mul_div_mul_left _ _ (mul_ne_zero hc hς)]
  unfold dev Zl Wr
  simp only [hF, hq]

theorem dev_shift (h Q : ℕ → ℂ) (m i j : ℕ) :
    dev h Q (i+m) (j+m) = dev (fun l => h (l+m)) (fun l => Q (l+m)) i j := by
  have hF : ∀ a b, Fu h Q (a+m) (b+m) = Fu (fun l => h (l+m)) (fun l => Q (l+m)) a b := fun a b => by
    unfold Fu
    rw [← Finset.sum_Ico_add' (Yr h Q) a b m]
    refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
    unfold Yr
    rw [Nat.add_right_comm l m 1]
  unfold dev Zl Wr
  rw [hF, show i + m + 1 = i + 1 + m by ring, show j + m + 1 = j + 1 + m by ring, hF]

#print axioms Ests.excl_left
#print axioms Ests.excl_right
#print axioms Ests.nested
#print axioms Ests.card_le_one

end XXZ.AnnalsGibbs.TBA.Seg
end
