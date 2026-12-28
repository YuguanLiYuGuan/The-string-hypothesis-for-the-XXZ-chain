import Original56.EdgePt
import Original56.PathLemma
import AnnalsGibbs.ClaudeTBADet

/-!
From the selection of the root in Lemma 5.1 to the signs of [a_L] and [a_R] (09_segments.tex:102-140), Δ = cos πα, 0 < α ≤ 1/2.

* `branch_small`: Proposition 3.2 and ξ → 0 bound a_L and a_R by K e^{-γN}, γ > 0; by (3.15) their exponents are therefore at
  most -γ (`le_of_exp_const`).
* `step_pos`, `row_pos`: hence the numbers g_U = -[a_L], g_V = -[a_R] at a segment of row r are positive, by induction on r.
* `pos_of_branch`, `gap_of_branch`: this is `Ang.Pos` at one point and `Ang.Gap` for the rows, the hypotheses of the statements on
  Lemma 5.1 and (5.3) in the library (`children_at`).
* `point_path`, `gap_path` (module `EdgeGap`): for the finite chains at (b,z), z ≤ 0, the input is Lemma 5.1 along the path from
  b = z = 0 (`small_path`), Proposition 3.2 and (3.15) (`pairs_path`, `pair_value`).  The positivity of T_j and ρ_j is not used;
  the solution of (4.22) enters only through the limit (4.28) in `pair_value`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original
open Lim Seg Plane Ang Bridge Bridge.Steps

/-! ### a_L and a_R on the selected branch -/

section Small
variable {N : ℕ → ℝ} {h Q : ℕ → ℕ → ℂ} {i k j : ℕ} {Hi Hk Hj I I1 I2 : ℝ}

/-- p_{i,i+1} = 1. -/
theorem near_self (hh : ∀ L l, h L l ≠ 0) (hQ : ∀ L l, Q L l ≠ 0) (i : ℕ) (γ : ℝ) :
    NearOne N γ fun L => Seg.p (h L) (Q L) i (i+1) := by
  refine ⟨0, Eventually.of_forall fun L => ?_⟩
  have e : Seg.p (h L) (Q L) i (i+1) = 1 := by
    unfold Seg.p
    rw [Fu_succ (hQ L), Fu_succ (hQ L), div_self (mul_ne_zero (hh L i) (hh L (i+1)))]
  simp [e]

theorem near_of (hh : ∀ L l, h L l ≠ 0) (hQ : ∀ L l, Q L l ≠ 0) (hik : i < k)
    (q : i + 1 < k → ∃ γ : ℝ, 0 < γ ∧ NearOne N γ fun L => Seg.p (h L) (Q L) i k) :
    ∃ γ : ℝ, 0 < γ ∧ NearOne N γ fun L => Seg.p (h L) (Q L) i k := by
  rcases (show i + 1 ≤ k from hik).eq_or_lt with e | e
  · subst e; exact ⟨1, one_pos, near_self hh hQ i 1⟩
  · exact q e

/-- **a_L and a_R on the branch ξ → 0** (09_segments.tex:102-106, 140): with one exponent γ > 0, |a_L| + |a_R| = O(e^{-γN}). -/
theorem branch_small (t : Tri N h Q i k j Hi Hk Hj I I1 I2) (hx : Tendsto (fun L => Seg.xi (h L) (Q L) i k j) atTop (𝓝 0))
    (q₀ : ∃ γ : ℝ, 0 < γ ∧ NearOne N γ fun L => Seg.p (h L) (Q L) i j)
    (q₁ : i + 1 < k → ∃ γ : ℝ, 0 < γ ∧ NearOne N γ fun L => Seg.p (h L) (Q L) i k)
    (q₂ : k + 1 < j → ∃ γ : ℝ, 0 < γ ∧ NearOne N γ fun L => Seg.p (h L) (Q L) k j) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ K : ℝ, ∀ᶠ L in atTop, ‖Seg.aL (h L) (Q L) i k j‖ ≤ K * Real.exp (-(γ * N L)) ∧
      ‖Seg.aR (h L) (Q L) i k j‖ ≤ K * Real.exp (-(γ * N L)) := by
  obtain ⟨g0, h0, n0⟩ := q₀
  obtain ⟨g1, h1, n1⟩ := near_of t.hh t.hQ t.ik q₁
  obtain ⟨g2, h2, n2⟩ := near_of t.hh t.hQ t.kj q₂
  have hN0 : ∀ᶠ L in atTop, 0 ≤ N L := t.hN.eventually_ge_atTop 0
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = min g0 (min g1 g2) := ⟨_, rfl⟩
  have p0 : 0 < γ := by rw [hγ]; exact lt_min h0 (lt_min h1 h2)
  have m0 := NearOne.mono n0 (show γ ≤ g0 by rw [hγ]; exact min_le_left _ _) hN0
  have m1 := NearOne.mono n1 (show γ ≤ g1 by rw [hγ]; exact (min_le_right _ _).trans (min_le_left _ _)) hN0
  have m2 := NearOne.mono n2 (show γ ≤ g2 by rw [hγ]; exact (min_le_right _ _).trans (min_le_right _ _)) hN0
  obtain ⟨K, hK⟩ := xi_rate t.hN p0 m0 m1 m2 hx (t.ids.mono fun L g => by
    rw [← g.2.2.1, ← g.2.2.2.1, ← g.2.1]; ring)
  obtain ⟨K₁, k1⟩ := m1
  obtain ⟨K₂, k2⟩ := m2
  have hn : ∀ᶠ L in atTop, ‖Seg.xi (h L) (Q L) i k j‖ < 1 := by
    have h' := hx.norm
    rw [norm_zero] at h'
    exact h'.eventually_lt_const zero_lt_one
  refine ⟨γ, p0, 2 * |K₁| + 2 * |K₂| + |K|, ?_⟩
  filter_upwards [hK, k1, k2, t.ids, hN0, hn] with L c c1 c2 g hL0 hx1
  have hE := Real.exp_pos (-(γ * N L))
  have hE2 : Real.exp (-(2 * γ * N L)) ≤ Real.exp (-(γ * N L)) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg p0.le hL0])
  have c' : ‖Seg.xi (h L) (Q L) i k j‖ ≤ |K| * Real.exp (-(γ * N L)) :=
    c.trans (mul_le_mul (le_abs_self K) hE2 (Real.exp_pos _).le (abs_nonneg K))
  have key : ∀ (p a : ℂ) (K' : ℝ), ‖p - 1‖ ≤ K' * Real.exp (-(γ * N L)) → 1 + a = p * (1 - Seg.xi (h L) (Q L) i k j) →
      ‖a‖ ≤ 2 * |K'| * Real.exp (-(γ * N L)) + |K| * Real.exp (-(γ * N L)) := fun p a K' b1 b2 => by
    have e1 : a = (p - 1) * (1 - Seg.xi (h L) (Q L) i k j) - Seg.xi (h L) (Q L) i k j := by linear_combination b2
    have n1 : ‖1 - Seg.xi (h L) (Q L) i k j‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    have n3 : ‖(p - 1) * (1 - Seg.xi (h L) (Q L) i k j)‖ ≤ |K'| * Real.exp (-(γ * N L)) * 2 := by
      rw [norm_mul]
      exact mul_le_mul (b1.trans (mul_le_mul_of_nonneg_right (le_abs_self K') hE.le)) n1 (norm_nonneg _) (by positivity)
    have n4 := norm_sub_le ((p - 1) * (1 - Seg.xi (h L) (Q L) i k j)) (Seg.xi (h L) (Q L) i k j)
    rw [← e1] at n4
    linarith
  have a1 := key _ _ K₁ c1 g.2.2.1
  have a2 := key _ _ K₂ c2 g.2.2.2.1
  have b1 : 0 ≤ |K₁| * Real.exp (-(γ * N L)) := by positivity
  have b2 : 0 ≤ |K₂| * Real.exp (-(γ * N L)) := by positivity
  constructor <;> nlinarith
end Small

/-! ### The induction on the rows -/

section Rows
variable {α x s : ℝ} {Λ : ℕ∞} {H : ℕ → ℝ → ℝ} {N : ℕ → ℝ} {e q : ℕ → ℕ → ℂ}
  {m m1 m2 : ℕ} {δ δ1 δ2 w w1 w2 : ℝ} {J J1 J2 γ1 γ2 : ℝ → ℝ}

/-- Two adjacent segments with midpoint offsets y1 and y2: if ξ → 0, then the exponents -g1 of a_L and -g2 of a_R are negative. -/
theorem step_pos (h : PtF α H Λ x s N e q) (t1 : Ptw.Ty α x s N e q m1 δ1 w1 J1) (t2 : Ptw.Ty α x s N e q m2 δ2 w2 J2)
    (t : Ptw.Ty α x s N e q (m1+m2) δ w J) (c1 : Ptw.TC α s N e q m1 δ1 w1 γ1) (c2 : Ptw.TC α s N e q m2 δ2 w2 γ2)
    (p1 : 1 ≤ m1) (p2 : 1 ≤ m2) {i : ℕ} {n : ℤ} {y y1 y2 g1 g2 : ℝ} (hy : |y| < w) (hy1 : |y1| < w1) (hy2 : |y2| < w2)
    (e1 : y1 + δ1 = y + δ) (e2 : y2 - δ2 = y - δ) (e3 : y1 - δ1 = y2 + δ2) (hs : s + 2 * i * (π*α) = y + δ + n * (2*π))
    (hg1 : γ1 |y1| + J y - Th x (y2+δ2) - J2 y2 = -g1) (hg2 : γ2 |y2| - J y - Th x (y2+δ2) + J1 y1 = -g2)
    (near : ∀ a b, i ≤ a → b ≤ i + (m1+m2) → (a = i ∨ a = i + m1) → (b = i + m1 ∨ b = i + (m1+m2)) → a + 1 < b →
      ∃ γ : ℝ, 0 < γ ∧ NearOne N γ fun n => Seg.p (e n) (q n) a b)
    (hx : Tendsto (fun n => Seg.xi (e n) (q n) i (i+m1) (i+(m1+m2))) atTop (𝓝 0)) :
    (m1 ≠ 1 → 0 < g1) ∧ (m2 ≠ 1 → 0 < g2) := by
  have hs1 : s + 2 * i * (π*α) = y1 + δ1 + n * (2*π) := by rw [e1]; exact hs
  obtain ⟨n1, h1⟩ := t1.right hs1
  rw [e3] at h1
  obtain ⟨n2, h2⟩ := t.right hs
  have t0 := Ptw.tri h t1 t2 t p1 p2 hy hy1 hy2 e1 e2 e3 hs h1 h2
  obtain ⟨γ, hγ, K, hK⟩ := branch_small t0 hx
    (near i (i+(m1+m2)) le_rfl le_rfl (Or.inl rfl) (Or.inr rfl) (by omega))
    (near i (i+m1) le_rfl (by omega) (Or.inl rfl) (Or.inl rfl))
    (near (i+m1) (i+(m1+m2)) (by omega) le_rfl (Or.inr rfl) (Or.inr rfl))
  constructor
  · intro hm
    have h3 := t0.lim_aL (c1 i n y1 hy1 hs1 hm)
    rw [hg1] at h3
    have h4 := le_of_exp_const h.hN h3 (hK.mono fun L g => g.1)
    linarith
  · intro hm
    have h3 := c2 (i+m1) n1 y2 hy2 h1 hm
    rw [Nat.add_assoc i m1 m2] at h3
    have h4 := t0.lim_aR h3
    rw [hg2] at h4
    have h5 := le_of_exp_const h.hN h4 (hK.mono fun L g => g.2)
    linarith

/-- The gaps of one row are positive on the selected branch. -/
theorem row_pos (hL : IsLen α Λ) (h : PtF α H Λ x s N e q) (hx : x ≠ 0) (hg : Gen α s)
    (near : ∀ i j, i + 1 < j → StrictSeg (hT α x s) i j → ∃ γ : ℝ, 0 < γ ∧ NearOne N γ fun n => Seg.p (e n) (q n) i j)
    (xi : ∀ i k j, StrictSeg (hT α x s) i j → MaxAt (hT α x s) i k j →
      Tendsto (fun n => Seg.xi (e n) (q n) i k j) atTop (𝓝 0)) {r : ℕ} (h1 : 1 ≤ r) (hr : (r:ℕ∞) ≤ Λ)
    (cU : Ptw.TC α s N e q (row α r).u ((row α r).σ * π * (row α r).A) (π * (row α r).c) (gaU α H r x))
    (cV : Ptw.TC α s N e q (row α r).v (-((row α r).σ * π * (row α r).c)) (π * (row α r).A) (gaV α H r x))
    {i : ℕ} {n : ℤ} {y : ℝ} (hy0 : y ≠ 0) (hy : |y| < π * (row α r).c)
    (hs : s + 2 * i * (π*α) = y + (row α r).σ * π * (row α r).d + n * (2*π)) :
    ((row α r).u ≠ 1 → 0 < gU α H r x |y|) ∧ ((row α r).v ≠ 1 → 0 < gV α H r x |y|) := by
  obtain ⟨tU, tV⟩ := Ptw.ty_row hL h h1 hr
  have tD := Ptw.ty_D h h1 hr
  have hσ := Plane.sg_cases α r
  have pu := u_pos α r h1
  have pv := v_pos α r
  have hcA : π * (row α r).c ≤ π * (row α r).A :=
    mul_le_mul_of_nonneg_left ((hL.adm h1 hr).inv r le_rfl).c_le Real.pi_pos.le
  have ht : 0 < |y| := abs_pos.2 hy0
  have oU : ∀ z, JU α H r x (-z) = -JU α H r x z := Jf_odd _ x
  have oV : ∀ z, JV α H r x (-z) = -JV α H r x z := Jf_odd _ x
  have oD : ∀ z, JD α H r x (-z) = -JD α H r x z := Jf_odd _ x
  have aU : |(π * (row α r).c - |y|)| = π * (row α r).c - |y| := abs_of_pos (by linarith)
  have aV : |(π * (row α r).A - |y|)| = π * (row α r).A - |y| := abs_of_pos (by linarith)
  have hne : (row α r).σ * y ≠ 0 := mul_ne_zero (by rcases hσ with h2 | h2 <;> rw [h2] <;> norm_num) hy0
  have hst : StrictSeg (hT α x s) i (i + ((row α r).u + (row α r).v)) :=
    (strict_hT hL hx s (by omega)).2 ⟨r, h1, hr, rfl, y, hy, ⟨n, hs⟩⟩
  have nr : ∀ k, MaxAt (hT α x s) i k (i + ((row α r).u + (row α r).v)) → ∀ a b, (a = i ∨ a = k) →
      (b = k ∨ b = i + ((row α r).u + (row α r).v)) → a + 1 < b →
      ∃ γ : ℝ, 0 < γ ∧ NearOne N γ fun n => Seg.p (e n) (q n) a b := by
    rintro k hk a b (rfl | rfl) (rfl | rfl) hab
    · exact near _ _ hab (hst.left hk)
    · exact near _ _ hab hst
    · omega
    · exact near _ _ hab (hst.right hk)
  rcases lt_or_gt_of_ne hne with h2 | h2
  · -- the left segment has length v_r and the offset y + σπA
    have ey : y = (row α r).σ * -|y| := by
      rcases hσ with h3 | h3 <;> rw [h3] at h2 ⊢
      · rw [abs_of_neg (by linarith)]; ring
      · rw [abs_of_pos (by linarith)]; ring
    have z1 : y + (row α r).σ * π * (row α r).A = (row α r).σ * (π * (row α r).A - |y|) := by linear_combination ey
    have z2 : y + (row α r).σ * π * (row α r).c = (row α r).σ * (π * (row α r).c - |y|) := by linear_combination ey
    have z3 : y + (row α r).σ * π * (row α r).c + (row α r).σ * π * (row α r).A =
      (row α r).σ * (π * ((row α r).A + (row α r).c) - |y|) := by linear_combination ey
    have b1 : |y + (row α r).σ * π * (row α r).A| = π * (row α r).A - |y| := by rw [z1, Ptw.abs_sg hσ, aV]
    have b2 : |y + (row α r).σ * π * (row α r).c| = π * (row α r).c - |y| := by rw [z2, Ptw.abs_sg hσ, aU]
    have j0 : JD α H r x y = -((row α r).σ * JD α H r x |y|) := by
      conv_lhs => rw [ey, Ptw.odd_sg oD hσ, oD, mul_neg]
    have j1 : JV α H r x (y + (row α r).σ * π * (row α r).A) = (row α r).σ * JV α H r x (π * (row α r).A - |y|) := by
      rw [z1, Ptw.odd_sg oV hσ]
    have j2 : JU α H r x (y + (row α r).σ * π * (row α r).c) = (row α r).σ * JU α H r x (π * (row α r).c - |y|) := by
      rw [z2, Ptw.odd_sg oU hσ]
    have j3 : Th x (y + (row α r).σ * π * (row α r).c + (row α r).σ * π * (row α r).A) =
      Th x (π * ((row α r).A + (row α r).c) - |y|) := by rw [z3, Ptw.even_sg x hσ]
    have hk := max_row hL hx hg h1 hr hy ⟨n, hs⟩ (Or.inr ⟨h2, rfl⟩)
    have hv := xi _ _ _ hst hk
    have nr' := nr _ hk
    rw [Nat.add_comm (row α r).u (row α r).v] at tD hv nr'
    exact (step_pos h tV tU tD cV cU pv pu (y1 := y + (row α r).σ * π * (row α r).A)
      (y2 := y + (row α r).σ * π * (row α r).c) (g1 := gV α H r x |y|) (g2 := gU α H r x |y|)
      hy (by rw [b1]; linarith) (by rw [b2]; linarith) (by unfold Step.d; ring) (by unfold Step.d; ring) (by ring) hs
      (by rw [b1, j0, j2, j3]; unfold gV; ring) (by rw [b2, j0, j1, j3]; unfold gU; ring)
      (fun a b _ _ ha hb hab => nr' a b ha hb hab) hv).symm
  · -- the left segment has length u_r and the offset y - σπc
    have ey : y = (row α r).σ * |y| := by
      rcases hσ with h3 | h3 <;> rw [h3] at h2 ⊢
      · rw [abs_of_pos (by linarith)]; ring
      · rw [abs_of_neg (by linarith)]; ring
    have z1 : y - (row α r).σ * π * (row α r).c = (row α r).σ * -(π * (row α r).c - |y|) := by linear_combination ey
    have z2 : y - (row α r).σ * π * (row α r).A = (row α r).σ * -(π * (row α r).A - |y|) := by linear_combination ey
    have z3 : y - (row α r).σ * π * (row α r).A + -((row α r).σ * π * (row α r).c) =
      (row α r).σ * -(π * ((row α r).A + (row α r).c) - |y|) := by linear_combination ey
    have b1 : |y - (row α r).σ * π * (row α r).c| = π * (row α r).c - |y| := by rw [z1, Ptw.abs_sg hσ, abs_neg, aU]
    have b2 : |y - (row α r).σ * π * (row α r).A| = π * (row α r).A - |y| := by rw [z2, Ptw.abs_sg hσ, abs_neg, aV]
    have j0 : JD α H r x y = (row α r).σ * JD α H r x |y| := by
      conv_lhs => rw [ey, Ptw.odd_sg oD hσ]
    have j1 : JU α H r x (y - (row α r).σ * π * (row α r).c) =
        -((row α r).σ * JU α H r x (π * (row α r).c - |y|)) := by rw [z1, Ptw.odd_sg oU hσ, oU, mul_neg]
    have j2 : JV α H r x (y - (row α r).σ * π * (row α r).A) =
        -((row α r).σ * JV α H r x (π * (row α r).A - |y|)) := by rw [z2, Ptw.odd_sg oV hσ, oV, mul_neg]
    have j3 : Th x (y - (row α r).σ * π * (row α r).A + -((row α r).σ * π * (row α r).c)) =
      Th x (π * ((row α r).A + (row α r).c) - |y|) := by rw [z3, Ptw.even_sg x hσ, Th_even]
    have hk := max_row hL hx hg h1 hr hy ⟨n, hs⟩ (Or.inl ⟨h2, rfl⟩)
    exact step_pos h tU tV tD cU cV pu pv (y1 := y - (row α r).σ * π * (row α r).c)
      (y2 := y - (row α r).σ * π * (row α r).A) (g1 := gU α H r x |y|) (g2 := gV α H r x |y|)
      hy (by rw [b1]; linarith) (by rw [b2]; linarith) (by unfold Step.d; ring) (by unfold Step.d; ring) (by ring) hs
      (by rw [b1, j0, j2, j3]; unfold gU; ring) (by rw [b2, j0, j1, j3]; unfold gV; ring)
      (fun a b _ _ ha hb hab => nr _ hk a b ha hb hab) (xi _ _ _ hst hk)

/-- **The signs of [a_L] and [a_R] at one point** (09_segments.tex:102-140): (3.15), Proposition 3.2 and the selected branch ξ → 0
give `Ang.Pos` in all rows. -/
theorem pos_of_branch (hL : IsLen α Λ) (h : PtF α H Λ x s N e q) (hx : x ≠ 0) (hg : Gen α s)
    (near : ∀ i j, i + 1 < j → StrictSeg (hT α x s) i j → ∃ γ : ℝ, 0 < γ ∧ NearOne N γ fun n => Seg.p (e n) (q n) i j)
    (xi : ∀ i k j, StrictSeg (hT α x s) i j → MaxAt (hT α x s) i k j →
      Tendsto (fun n => Seg.xi (e n) (q n) i k j) atTop (𝓝 0)) (R : ℕ) (hR : (R:ℕ∞) ≤ Λ) : Ang.Pos α H (R+1) x s := by
  induction R with
  | zero => intro r h1 h2; omega
  | succ R ih =>
    have ih := ih (le_trans (by exact_mod_cast Nat.le_succ R) hR)
    intro r h1 h2 i n y hy hs
    rcases (Nat.lt_succ_iff.1 h2).lt_or_eq with h3 | rfl
    · exact ih r h1 h3 i n y hy hs
    · have hy0 : y ≠ 0 := by
        rintro rfl
        obtain ⟨M, hM⟩ := (Ptw.ty_D h h1 hR).ph
        refine hg (2 * n + M) (-(((row α (R+1)).u + (row α (R+1)).v : ℕ) : ℤ) - 2 * i) ?_
        push_cast at hM ⊢
        linear_combination hs + hM
      obtain ⟨cU, cV⟩ := Ptw.tc_row hL h ih h1 le_rfl hR
      exact ⟨hy0, row_pos hL h hx hg near xi h1 hR cU cV hy0 hy hs⟩
end Rows

/-- **The positive gaps of all rows from the selected branch**: at almost every point one sequence with (3.15), Proposition 3.2
and ξ → 0 is enough. -/
theorem gap_of_branch {α : ℝ} {Λ : ℕ∞} {H : ℕ → ℝ → ℝ} (hL : IsLen α Λ)
    (h : ∀ᵐ p : ℝ × ℝ, ∃ (N : ℕ → ℝ) (e q : ℕ → ℕ → ℂ), PtF α H Λ p.1 p.2 N e q ∧
      (∀ i j, i + 1 < j → StrictSeg (hT α p.1 p.2) i j → ∃ γ : ℝ, 0 < γ ∧ NearOne N γ fun n => Seg.p (e n) (q n) i j) ∧
      ∀ i k j, StrictSeg (hT α p.1 p.2) i j → MaxAt (hT α p.1 p.2) i k j →
        Tendsto (fun n => Seg.xi (e n) (q n) i k j) atTop (𝓝 0)) (r : ℕ) (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ) : Ang.Gap α H r := by
  have h3 : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 ∧ Gen α p.2 := by
    rw [Measure.volume_eq_prod]
    exact (Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume 0)).and (Measure.quasiMeasurePreserving_snd.ae (ae_gen α))
  have h4 := h.and h3
  rw [Measure.volume_eq_prod] at h4
  have h5 := Lim.ae_shift h4 ((row α r).σ * π * (row α r).d)
  rw [← Measure.volume_eq_prod] at h5
  filter_upwards [h5] with p k5 hp
  obtain ⟨⟨N, e, q, k1, k2, k3⟩, hx, hg⟩ := k5
  obtain ⟨-, a, b⟩ := pos_of_branch hL k1 hx hg k2 k3 r h2 r h1 (Nat.lt_succ_self r) 0 0 p.2
    (by rw [abs_of_pos hp.1]; exact hp.2) (by push_cast; ring)
  rw [abs_of_pos hp.1] at a b
  exact ⟨a, b⟩

end XXZ.AnnalsGibbs.TBA.Original

#print axioms XXZ.AnnalsGibbs.TBA.Original.branch_small
#print axioms XXZ.AnnalsGibbs.TBA.Original.pos_of_branch
#print axioms XXZ.AnnalsGibbs.TBA.Original.gap_of_branch
