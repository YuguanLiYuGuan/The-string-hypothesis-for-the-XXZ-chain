import AnnalsGibbs.ClaudeTBAOrdE
import AnnalsGibbs.ClaudeTBAGapC22
import AnnalsGibbs.ClaudeTBAGapC25

/-!
The combinatorics of the insertion order of the edges (13b_precision.tex:91-111), for heights H and exponents E on ℕ.

`insertion_margin`: when each insertion of the strongest interior edge k of a strict segment puts it above the two children by γ,
E_l ≤ E_k - γ for every interior edge l.  `first_outer`, `first_left`, `first_right`, `ends_dominate`: a segment whose ends are
inserted earlier lies below its two ends.  `hT_cont`, `maxAt_open`: for the heights of Δ = cos πα < 1 the strict segments and
their maxima are locally constant.  `outer_avoid`: for irrational α the two edges next to the cut that enclose a segment.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original

/-! ### EdgeOrd -/
section Order
open Seg
variable {H E : ℕ → ℝ} {i₀ j₀ : ℕ}

theorem insertion_margin {γ : ℝ} (top : ∀ i j, i₀ ≤ i → j ≤ j₀ → StrictSeg H i j → i + 1 < j → ∃ k, MaxAt H i k j)
    (hs : StrictSeg H i₀ j₀) (h : ∀ i k j e, i₀ ≤ i → j ≤ j₀ → StrictSeg H i j → MaxAt H i k j →
      (MaxAt H i e k ∨ MaxAt H k e j) → E e ≤ E k)
    {k : ℕ} (hk : MaxAt H i₀ k j₀) (hγ : ∀ e, (MaxAt H i₀ e k ∨ MaxAt H k e j₀) → E e ≤ E k - γ) :
    ∀ l, i₀ < l → l < j₀ → l ≠ k → E l ≤ E k - γ := by
  have key : ∀ d i j k, j - i ≤ d → i₀ ≤ i → j ≤ j₀ → StrictSeg H i j → MaxAt H i k j →
      ∀ l, i < l → l < j → E l ≤ E k := by
    intro d
    induction d with
    | zero => intro i j k h1 _ _ h2 _ l h3 h4; exact absurd h2.1 (by omega)
    | succ d ih =>
      intro i j k h1 h2 h3 h4 h5 l h6 h7
      obtain ⟨a1, a2⟩ : i < k ∧ k < j := ⟨h5.1, h5.2.1⟩
      rcases lt_trichotomy l k with h8 | h8 | h8
      · obtain ⟨e, he⟩ := top i k h2 (by omega) (h4.left h5) (by omega)
        exact (ih i k e (by omega) h2 (by omega) (h4.left h5) he l h6 h8).trans (h i k j e h2 h3 h4 h5 (Or.inl he))
      · exact (congrArg E h8).le
      · obtain ⟨e, he⟩ := top k j (by omega) h3 (h4.right h5) (by omega)
        exact (ih k j e (by omega) (by omega) h3 (h4.right h5) he l h8 h7).trans (h i k j e h2 h3 h4 h5 (Or.inr he))
  intro l h1 h2 h3
  obtain ⟨a1, a2⟩ : i₀ < k ∧ k < j₀ := ⟨hk.1, hk.2.1⟩
  rcases lt_or_gt_of_ne h3 with h4 | h4
  · obtain ⟨e, he⟩ := top i₀ k le_rfl a2.le (hs.left hk) (by omega)
    exact (key _ i₀ k e le_rfl le_rfl a2.le (hs.left hk) he l h1 h4).trans (hγ e (Or.inl he))
  · obtain ⟨e, he⟩ := top k j₀ a1.le le_rfl (hs.right hk) (by omega)
    exact (key _ k j₀ e le_rfl a1.le le_rfl (hs.right hk) he l h4 h2).trans (hγ e (Or.inr he))

theorem first_outer (hs : StrictSeg H i₀ j₀) {m n k : ℕ} (h1 : i₀ < m) (h2 : n < j₀) (hk : m ≤ k ∧ k ≤ n)
    (hmax : ∀ l, m ≤ l → l ≤ n → H l ≤ H k) (hne : ∀ l, i₀ < l → l < j₀ → l ≠ k → H l ≠ H k) :
    ∃ i j, i₀ ≤ i ∧ i < m ∧ n < j ∧ j ≤ j₀ ∧ StrictSeg H i j ∧ MaxAt H i k j := by
  classical
  have hk0 := hs.2 k (by omega) (by omega)
  have e1 : ∃ j, n < j ∧ H k < H j := ⟨j₀, h2, hk0.2⟩
  obtain ⟨j1, j2⟩ := Nat.find_spec e1
  have j3 : Nat.find e1 ≤ j₀ := Nat.find_min' e1 ⟨h2, hk0.2⟩
  have j4 : ∀ l, n < l → l < Nat.find e1 → H l ≤ H k := fun l a b => by
    by_contra h; exact Nat.find_min e1 b ⟨a, not_le.1 h⟩
  obtain ⟨i, ⟨i0, i1, i2⟩, i3⟩ : ∃ i, (i₀ ≤ i ∧ i < m ∧ H k < H i) ∧ ∀ l, i < l → l < m → H l ≤ H k := by
    refine ⟨Nat.findGreatest (fun i => H k < H i) (m-1), ⟨?_, ?_, ?_⟩, ?_⟩
    · exact Nat.le_findGreatest (by omega) hk0.1
    · exact lt_of_le_of_lt (Nat.findGreatest_le _) (by omega)
    · exact Nat.findGreatest_spec (P := fun i => H k < H i) (m := i₀) (by omega) hk0.1
    · intro l a b; exact not_lt.1 (Nat.findGreatest_is_greatest a (by omega))
  have key : ∀ l, i < l → l < Nat.find e1 → H l ≤ H k := fun l a b => by
    rcases lt_or_ge l m with h | h
    · exact i3 l a h
    rcases le_or_gt l n with h' | h'
    · exact hmax l h h'
    · exact j4 l h' b
  exact ⟨i, Nat.find e1, i0, i1, j1, j3, ⟨by omega, fun l a b => ⟨(key l a b).trans_lt i2, (key l a b).trans_lt j2⟩⟩,
    ⟨by omega, by omega, fun l a b c => lt_of_le_of_ne (key l a b) (hne l (by omega) (by omega) c)⟩⟩

/-- The left end i of a strict segment is inserted before its interior. -/
theorem first_left (hs : StrictSeg H i₀ j₀) {i j : ℕ} (h1 : i₀ < i) (h2 : j ≤ j₀) (hij : StrictSeg H i j)
    (hi : ∀ l, i₀ < l → l < j₀ → l ≠ i → H l ≠ H i) :
    ∃ i' j', i₀ ≤ i' ∧ i' < i ∧ j ≤ j' ∧ j' ≤ j₀ ∧ StrictSeg H i' j' ∧ MaxAt H i' i j' := by
  have h3 := hij.1
  obtain ⟨i', j', a1, a2, a3, a4, a5, a6⟩ := first_outer hs (m := i) (n := j-1) (k := i) h1 (by omega) ⟨le_rfl, by omega⟩
    (fun l b1 b2 => by
      rcases b1.eq_or_lt with rfl | b3
      · exact le_rfl
      · exact (hij.2 l b3 (by omega)).1.le) hi
  exact ⟨i', j', a1, a2, by omega, a4, a5, a6⟩

/-- The right end j of a strict segment is inserted before its interior. -/
theorem first_right (hs : StrictSeg H i₀ j₀) {i j : ℕ} (h1 : i₀ ≤ i) (h2 : j < j₀) (hij : StrictSeg H i j)
    (hj : ∀ l, i₀ < l → l < j₀ → l ≠ j → H l ≠ H j) :
    ∃ i' j', i₀ ≤ i' ∧ i' ≤ i ∧ j < j' ∧ j' ≤ j₀ ∧ StrictSeg H i' j' ∧ MaxAt H i' j j' := by
  have h3 := hij.1
  obtain ⟨i', j', a1, a2, a3, a4, a5, a6⟩ := first_outer hs (m := i+1) (n := j) (k := j) (by omega) h2 ⟨by omega, le_rfl⟩
    (fun l b1 b2 => by
      rcases b2.eq_or_lt with rfl | b3
      · exact le_rfl
      · exact (hij.2 l (by omega) b3).2.le) hj
  exact ⟨i', j', a1, by omega, a3, a4, a5, a6⟩

theorem ends_dominate (h : ∀ i k j, i₀ ≤ i → j ≤ j₀ → StrictSeg H i j → MaxAt H i k j → ∀ l, i < l → l < j → l ≠ k → E l < E k)
    (hs : StrictSeg H i₀ j₀) {i j : ℕ} (h1 : i₀ < i) (h2 : j < j₀) (hij : StrictSeg H i j)
    (hi : ∀ l, i₀ < l → l < j₀ → l ≠ i → H l ≠ H i) (hj : ∀ l, i₀ < l → l < j₀ → l ≠ j → H l ≠ H j) :
    ∀ l, i < l → l < j → E l < E i ∧ E l < E j := by
  intro l a b
  obtain ⟨i', j', c1, c2, c3, c4, c5, c6⟩ := first_left hs h1 h2.le hij hi
  obtain ⟨i'', j'', d1, d2, d3, d4, d5, d6⟩ := first_right hs h1.le h2 hij hj
  exact ⟨h i' i j' c1 c4 c5 c6 l (by omega) (by omega) (by omega), h i'' j j'' d1 d4 d5 d6 l (by omega) (by omega) (by omega)⟩
end Order

section OrderAngle
open Lim Seg Plane Ang
theorem hT_cont {α x₀ s₀ : ℝ} (hx : x₀ ≠ 0) (l : ℕ) :
    ContinuousAt (fun p : ℝ × ℝ => hT α p.1 p.2 l) (x₀, s₀) := by
  have h1 : Continuous fun p : ℝ × ℝ => (Real.cosh p.1 + Real.cos (p.2 + 2 * l * (π*α))) / 2 := by fun_prop
  have h2 : 0 < (Real.cosh x₀ + Real.cos (s₀ + 2 * l * (π*α))) / 2 := by
    linarith [Real.one_lt_cosh.2 hx, Real.neg_one_le_cos (s₀ + 2 * l * (π*α))]
  have h3 : ContinuousAt (fun p : ℝ × ℝ => (Real.cosh p.1 + Real.cos (p.2 + 2 * l * (π*α))) / 2) (x₀, s₀) := h1.continuousAt
  unfold hT Th
  exact (h3.log h2.ne').div_const 2

/-- The insertion order is locally constant off ties. -/
theorem maxAt_open {α x₀ s₀ : ℝ} (hx : x₀ ≠ 0) {i k j : ℕ} (hs : StrictSeg (hT α x₀ s₀) i j) (hk : MaxAt (hT α x₀ s₀) i k j) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, s₀), StrictSeg (hT α p.1 p.2) i j ∧ MaxAt (hT α p.1 p.2) i k j := by
  have lt : ∀ l l' : ℕ, hT α x₀ s₀ l < hT α x₀ s₀ l' → ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, s₀), hT α p.1 p.2 l < hT α p.1 p.2 l' :=
    fun l l' h => (hT_cont hx l).eventually_lt (hT_cont hx l') h
  have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, s₀), ∀ l ∈ Finset.Ioo i j, hT α p.1 p.2 l < hT α p.1 p.2 i ∧
      hT α p.1 p.2 l < hT α p.1 p.2 j ∧ (l ≠ k → hT α p.1 p.2 l < hT α p.1 p.2 k) := by
    refine (Filter.eventually_all_finset _).2 fun l hl => ?_
    rw [Finset.mem_Ioo] at hl
    refine (lt l i (hs.2 l hl.1 hl.2).1).and ((lt l j (hs.2 l hl.1 hl.2).2).and ?_)
    by_cases hlk : l = k
    · exact Eventually.of_forall fun p h => absurd hlk h
    · exact (lt l k (hk.2.2 l hl.1 hl.2 hlk)).mono fun p h _ => h
  filter_upwards [h1] with p h
  exact ⟨⟨hs.1, fun l a b => ⟨(h l (Finset.mem_Ioo.2 ⟨a, b⟩)).1, (h l (Finset.mem_Ioo.2 ⟨a, b⟩)).2.1⟩⟩,
    hk.1, hk.2.1, fun l a b c => (h l (Finset.mem_Ioo.2 ⟨a, b⟩)).2.2 c⟩

theorem outer_avoid {α s : ℝ} (hL : IsLen α ⊤) {a b : ℤ} (hab : a ≤ b)
    (h0 : ∀ l : ℤ, a ≤ l → l ≤ b → 0 < dpi (π + (s + 2 * l * (π*α)))) :
    ∃ I J : ℤ, I < a ∧ b < J ∧ ∀ l : ℤ, I < l → l < J →
      dpi (π + (s + 2 * I * (π*α))) < dpi (π + (s + 2 * l * (π*α))) ∧
        dpi (π + (s + 2 * J * (π*α))) < dpi (π + (s + 2 * l * (π*α))) := by
  set g : ℤ → ℝ := fun l => dpi (π + (s + 2 * l * (π*α))) with hg
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.Icc a b) g ⟨a, Finset.mem_Icc.2 ⟨le_rfl, hab⟩⟩
  rw [Finset.mem_Icc] at hj
  obtain ⟨K, hK⟩ := closer_bounded hL (h0 j hj.1 hj.2)
  obtain ⟨⟨r, r1, -, r2⟩, t, t1, -, t2⟩ := hK (π + (s + 2 * j * (π*α))) le_rfl
  have r3 : g (j + r) < g j := by
    rw [hg]; beta_reduce
    convert r2 using 2; push_cast; ring
  have t3 : g (j - t) < g j := by
    rw [hg]; beta_reduce
    convert t2 using 2; push_cast; ring
  have r4 : b < j + r := by
    by_contra h1
    exact absurd (hmin (j + r) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) (not_le.2 r3)
  have t4 : j - t < a := by
    by_contra h1
    exact absurd (hmin (j - t) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) (not_le.2 t3)
  obtain ⟨J, ⟨J1, J2⟩, J3⟩ := Int.exists_least_of_bdd (P := fun l => b < l ∧ g l < g j) ⟨b, fun l h => h.1.le⟩ ⟨_, r4, r3⟩
  obtain ⟨I, ⟨I1, I2⟩, I3⟩ := Int.exists_greatest_of_bdd (P := fun l => l < a ∧ g l < g j) ⟨a, fun l h => h.1.le⟩ ⟨_, t4, t3⟩
  refine ⟨I, J, I1, J1, fun l l1 l2 => ?_⟩
  have key : g j ≤ g l := by
    by_contra h1
    rw [not_le] at h1
    rcases lt_or_ge l a with h2 | h2
    · exact absurd (I3 l ⟨h2, h1⟩) (by omega)
    rcases lt_or_ge b l with h3 | h3
    · exact absurd (J3 l ⟨h3, h1⟩) (by omega)
    exact absurd (hmin l (Finset.mem_Icc.2 ⟨h2, h3⟩)) (not_le.2 h1)
  exact ⟨I2.trans_le key, J2.trans_le key⟩
end OrderAngle

#print axioms insertion_margin
#print axioms first_outer
#print axioms first_left
#print axioms first_right
#print axioms ends_dominate
#print axioms hT_cont
#print axioms maxAt_open
#print axioms outer_avoid

end XXZ.AnnalsGibbs.TBA.Original
