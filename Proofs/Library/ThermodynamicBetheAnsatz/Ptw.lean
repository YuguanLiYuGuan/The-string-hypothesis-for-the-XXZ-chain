import AnnalsGibbs.ClaudeTBAGapD
import AnnalsGibbs.ClaudeTBAOrd

/-!
The recursion over the rows at one point (x,s) (09_segments.tex, Section 5.1).  A segment (i,i+D_r) whose left edge has
the offset y + σπd, |y| < πc, is split at an interior maximum into segments of the lengths u_r and v_r.  If σy > 0 the left
one has length u_r and the offset y - σπc, and the right one has length v_r and the offset y - σπA.  If σy < 0 the left one
has length v_r and the offset y + σπA, and the right one has length u_r and the offset y + σπc.  Both orientations are
treated by `Ptw.step`, which concerns two adjacent segments of arbitrary types.

`Pos R` says that the gaps g_U, g_V are positive in all rows r < R at the segments that start at an edge of the point (x,s).
Then the exponents of C_ij are known in all rows r ≤ R (`Ptw.tc_row`), the gaps of row R are nonnegative (`gaps_nonneg`), and if
they are positive the limits of [Z_ij] satisfy the implications of `gaps_E`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Seg

/-- The gaps of the rows r < R are positive at all segments of length D_r with |y| < πc_r that start at an edge i of the point
(x,s), and their midpoints have offsets y ≠ 0. -/
def Pos (α : ℝ) (H : ℕ → ℝ → ℝ) (R : ℕ) (x s : ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r < R → ∀ (i : ℕ) (n : ℤ) (y : ℝ), |y| < π * (row α r).c →
    s + 2 * i * (π*α) = y + (row α r).σ * π * (row α r).d + n * (2*π) →
    y ≠ 0 ∧ ((row α r).u ≠ 1 → 0 < gU α H r x |y|) ∧ ((row α r).v ≠ 1 → 0 < gV α H r x |y|)

namespace Ptw

/-! ### Segments of one type -/

section Types
variable (α x s : ℝ) (N : ℕ → ℝ) (e q : ℕ → ℕ → ℂ)

/-- The segments (i,i+m) whose left edge has the offset y + δ with |y| < w.  The right edge has the offset y - δ, and
[A] = H_left + J(y), [B] = H_right - J(y). -/
structure Ty (m : ℕ) (δ w : ℝ) (J : ℝ → ℝ) : Prop where
  ph : ∃ M : ℤ, δ + m * (π*α) = M * π
  ab : ∀ (i : ℕ) (n : ℤ) (y : ℝ), |y| < w → s + 2 * i * (π*α) = y + δ + n * (2*π) →
    Lm N (fun L => Fu (e L) (q L) i (i+m)) (Th x (y+δ) + J y) ∧
      Lm N (fun L => Fu (e L) (q L) (i+1) (i+m+1)) (Th x (y-δ) - J y)

/-- [C] = γ(|y|) at these segments if m ≠ 1.  For m = 1 we have C = 0. -/
def TC (m : ℕ) (δ w : ℝ) (γ : ℝ → ℝ) : Prop := ∀ (i : ℕ) (n : ℤ) (y : ℝ), |y| < w →
  s + 2 * i * (π*α) = y + δ + n * (2*π) → m ≠ 1 → Lm N (fun L => Fu (e L) (q L) (i+1) (i+m)) (γ |y|)

/-- J(y) - (V(y-δ-a) - V(y+δ+a)), the limit of [Z] at a segment of this type. -/
def Ee (V : ℝ → ℝ) (J : ℝ → ℝ) (δ y : ℝ) : ℝ := J y - (V (y - δ - π*α) - V (y + δ + π*α))

end Types

variable {α x s : ℝ} {Λ : ℕ∞} {H : ℕ → ℝ → ℝ} {V : ℝ → ℝ} {N κ : ℕ → ℝ} {e q : ℕ → ℕ → ℂ}
  {m m1 m2 : ℕ} {δ δ1 δ2 w w1 w2 : ℝ} {J J1 J2 γ γ1 γ2 : ℝ → ℝ}

theorem Ty.mono (h : Ty α x s N e q m δ w J) {w' : ℝ} (hw : w' ≤ w) : Ty α x s N e q m δ w' J :=
  ⟨h.ph, fun i n y hy hs => h.ab i n y (hy.trans_le hw) hs⟩

theorem TC.mono (h : TC α s N e q m δ w γ) {w' : ℝ} (hw : w' ≤ w) : TC α s N e q m δ w' γ :=
  fun i n y hy hs => h i n y (hy.trans_le hw) hs

/-- The offset of the right edge. -/
theorem Ty.right (h : Ty α x s N e q m δ w J) {i : ℕ} {n : ℤ} {y : ℝ} (hs : s + 2 * i * (π*α) = y + δ + n * (2*π)) :
    ∃ n' : ℤ, s + 2 * ((i+m : ℕ) : ℝ) * (π*α) = y - δ + n' * (2*π) := by
  obtain ⟨M, hM⟩ := h.ph
  refine ⟨n + M, ?_⟩
  push_cast
  linear_combination hs + 2 * hM

theorem TC.or (h : TC α s N e q m δ w γ) {i : ℕ} {n : ℤ} {y : ℝ} (hy : |y| < w)
    (hs : s + 2 * i * (π*α) = y + δ + n * (2*π)) : (∀ᶠ L in atTop, Fu (e L) (q L) (i+1) (i+m) = 0) ∨
      Lm N (fun L => Fu (e L) (q L) (i+1) (i+m)) (γ |y|) := by
  by_cases hm : m = 1
  · exact Or.inl (Eventually.of_forall fun L => by rw [hm]; exact Fu_self _)
  · exact Or.inr (h i n y hy hs hm)

theorem TC.or_lt (h : TC α s N e q m δ w γ) {i : ℕ} {n : ℤ} {y g : ℝ} (hy : |y| < w)
    (hs : s + 2 * i * (π*α) = y + δ + n * (2*π)) (hg : m ≠ 1 → g < 0) :
    (∀ᶠ L in atTop, Fu (e L) (q L) (i+1) (i+m) = 0) ∨
      (Lm N (fun L => Fu (e L) (q L) (i+1) (i+m)) (γ |y|) ∧ g < 0) := by
  by_cases hm : m = 1
  · exact Or.inl (Eventually.of_forall fun L => by rw [hm]; exact Fu_self _)
  · exact Or.inr ⟨h i n y hy hs hm, hg hm⟩

/-! ### Two adjacent segments -/

section Step
variable (h : PtF α H Λ x s N e q)
include h

/-- The edge l at the offset z. -/
theorem edge {l : ℕ} {n : ℤ} {z : ℝ} (hs : s + 2 * l * (π*α) = z + n * (2*π)) :
    Tendsto (fun L => lg (N L) (e L l)) atTop (𝓝 (Th x z)) := by
  have h1 := h.le l
  rwa [hs, Th_per] at h1

omit h in
/-- Q_l lies below the edge l. -/
theorem pot_l (hq : ∀ l : ℕ, Tendsto (fun L => lg (N L) (q L l) - κ L) atTop (𝓝 (V (s + (2 * l - 1) * (π*α)))))
    (hV : ∀ (s : ℝ) (m : ℤ), V (s + m * (2*π)) = V s) {l : ℕ} {n : ℤ} {z : ℝ}
    (hs : s + 2 * l * (π*α) = z + n * (2*π)) : Tendsto (fun L => lg (N L) (q L l) - κ L) atTop (𝓝 (V (z - π*α))) := by
  have h1 := hq l
  rwa [show s + (2 * (l:ℝ) - 1) * (π*α) = z - π*α + n * (2*π) by linear_combination hs, hV] at h1

omit h in
/-- Q_{l+1} lies above the edge l. -/
theorem pot_r (hq : ∀ l : ℕ, Tendsto (fun L => lg (N L) (q L l) - κ L) atTop (𝓝 (V (s + (2 * l - 1) * (π*α)))))
    (hV : ∀ (s : ℝ) (m : ℤ), V (s + m * (2*π)) = V s) {l : ℕ} {n : ℤ} {z : ℝ}
    (hs : s + 2 * l * (π*α) = z + n * (2*π)) :
    Tendsto (fun L => lg (N L) (q L (l+1)) - κ L) atTop (𝓝 (V (z + π*α))) := by
  have h1 := hq (l+1)
  rwa [show s + (2 * ((l+1:ℕ):ℝ) - 1) * (π*α) = z + π*α + n * (2*π) by push_cast; linear_combination hs, hV] at h1

/-- The strict triple i < i+m1 < i+m1+m2 for two adjacent segments with midpoint offsets y1 and y2. -/
theorem tri (t1 : Ty α x s N e q m1 δ1 w1 J1) (t2 : Ty α x s N e q m2 δ2 w2 J2) (t : Ty α x s N e q (m1+m2) δ w J)
    (p1 : 1 ≤ m1) (p2 : 1 ≤ m2) {i : ℕ} {n n1 n2 : ℤ} {y y1 y2 : ℝ} (hy : |y| < w) (hy1 : |y1| < w1) (hy2 : |y2| < w2)
    (e1 : y1 + δ1 = y + δ) (e2 : y2 - δ2 = y - δ) (e3 : y1 - δ1 = y2 + δ2)
    (hs : s + 2 * i * (π*α) = y + δ + n * (2*π)) (h1 : s + 2 * ((i+m1 : ℕ) : ℝ) * (π*α) = y2 + δ2 + n1 * (2*π))
    (h2 : s + 2 * ((i+(m1+m2) : ℕ) : ℝ) * (π*α) = y - δ + n2 * (2*π)) :
    Tri N e q i (i+m1) (i+(m1+m2)) (Th x (y+δ)) (Th x (y2+δ2)) (Th x (y-δ)) (J y) (J1 y1) (J2 y2) := by
  obtain ⟨a, b⟩ := t.ab i n y hy hs
  obtain ⟨a1, b1⟩ := t1.ab i n y1 hy1 (by rw [e1]; exact hs)
  obtain ⟨a2, b2⟩ := t2.ab (i+m1) n1 y2 hy2 h1
  rw [e1] at a1
  rw [e3] at b1
  rw [Nat.add_assoc i m1 m2] at a2 b2
  rw [e2] at b2
  exact ⟨h.hN, h.he, h.hq, by omega, by omega, edge h hs, edge h h1, edge h h2, a, b, a1, b1, a2, b2⟩

/-- Two adjacent segments (i,k), (k,j): a_L vanishes or [a_L] = -g1 < 0, a_R vanishes or [a_R] = -g2 < 0, and ξ vanishes or
[ξ] = -(g1+g2). -/
structure Small (N : ℕ → ℝ) (e q : ℕ → ℕ → ℂ) (i k j : ℕ) (g1 g2 : ℝ) : Prop where
  xi : Sma N (fun L => Seg.xi (e L) (q L) i k j) (-(g1 + g2))
  aL : Sma N (fun L => Seg.aL (e L) (q L) i k j) (-g1)
  aR : Sma N (fun L => Seg.aR (e L) (q L) i k j) (-g2)

/-- The comparison for two adjacent segments of the types 1 and 2 whose union is a segment of the type (m1+m2, δ, w, J).
Here -g1 and -g2 are the exponents of a_L and a_R. -/
theorem step (t1 : Ty α x s N e q m1 δ1 w1 J1) (t2 : Ty α x s N e q m2 δ2 w2 J2) (t : Ty α x s N e q (m1+m2) δ w J)
    (c1 : TC α s N e q m1 δ1 w1 γ1) (c2 : TC α s N e q m2 δ2 w2 γ2) (p1 : 1 ≤ m1) (p2 : 1 ≤ m2)
    {i : ℕ} {n : ℤ} {y y1 y2 g1 g2 : ℝ} (hy : |y| < w) (hy1 : |y1| < w1) (hy2 : |y2| < w2)
    (e1 : y1 + δ1 = y + δ) (e2 : y2 - δ2 = y - δ) (e3 : y1 - δ1 = y2 + δ2) (hs : s + 2 * i * (π*α) = y + δ + n * (2*π))
    (hg1 : γ1 |y1| + J y - Th x (y2+δ2) - J2 y2 = -g1) (hg2 : γ2 |y2| - J y - Th x (y2+δ2) + J1 y1 = -g2) :
    ((m1 ≠ 1 → 0 ≤ g1) ∧ (m2 ≠ 1 → 0 ≤ g2)) ∧
    ((m1 ≠ 1 → 0 < g1) → (m2 ≠ 1 → 0 < g2) →
      Small N e q i (i+m1) (i+(m1+m2)) g1 g2 ∧
      Lm N (fun L => Fu (e L) (q L) (i+1) (i+(m1+m2))) (Th x (y2+δ2) - J1 y1 + J2 y2) ∧
      (∀ (V : ℝ → ℝ) (κ : ℕ → ℝ), (∀ l : ℕ, Tendsto (fun L => lg (N L) (q L l) - κ L) atTop (𝓝 (V (s + (2 * l - 1) * (π*α))))) →
        (∀ (s : ℝ) (m : ℤ), V (s + m * (2*π)) = V s) →
        (0 ≤ Ee α V J δ y → Ee α V J1 δ1 y1 = 0) ∧ (Ee α V J δ y ≤ 0 → Ee α V J2 δ2 y2 = 0))) := by
  have hs1 : s + 2 * i * (π*α) = y1 + δ1 + n * (2*π) := by rw [e1]; exact hs
  obtain ⟨n1, h1⟩ := t1.right hs1
  rw [e3] at h1
  obtain ⟨n2, h2⟩ := t.right hs
  have t0 := tri h t1 t2 t p1 p2 hy hy1 hy2 e1 e2 e3 hs h1 h2
  have d1 := c1.or hy1 hs1
  have d2 := c2.or hy2 h1
  rw [Nat.add_assoc i m1 m2] at d2
  refine ⟨⟨fun hm => ?_, fun hm => ?_⟩, fun q1 q2 => ?_⟩
  · have h3 := t0.left_nonpos (c1 i n y1 hy1 hs1 hm) d2
    linarith
  · have h3 := c2 (i+m1) n1 y2 hy2 h1 hm
    rw [Nat.add_assoc i m1 m2] at h3
    have h4 := t0.right_nonpos d1 h3
    linarith
  · have f1 := c1.or_lt (g := γ1 |y1| + J y - Th x (y2+δ2) - J2 y2) hy1 hs1 fun hm => by linarith [q1 hm]
    have f2 := c2.or_lt (g := γ2 |y2| - J y - Th x (y2+δ2) + J1 y1) hy2 h1 fun hm => by linarith [q2 hm]
    rw [Nat.add_assoc i m1 m2] at f2
    refine ⟨⟨?_, ?_, ?_⟩, t0.lim_C f1 f2, fun V κ hq hV => ⟨fun hE => ?_, fun hE => ?_⟩⟩
    · have h5 := t0.sma_xi f1 f2
      rwa [hg1, hg2, ← neg_add] at h5
    · have h5 := t0.sma_L f1
      rwa [hg1] at h5
    · have h5 := t0.sma_R f2
      rwa [hg2] at h5
    · unfold Ee
      rw [e3, e1]
      exact t0.left_E f1 (pot_r hq hV hs) (pot_l hq hV h1) (pot_l hq hV h2) hE
    · unfold Ee
      rw [e2]
      exact t0.right_E f2 (pot_r hq hV hs) (pot_r hq hV h1) (pot_l hq hV h2) hE

end Step

/-! ### The types of the rows -/

theorem JU_one (y : ℝ) : JU α H 1 x y = 0 := by
  unfold JU Jf
  rw [show XUh α H 1 = fun _ => 0 from funext fun κ => (X_one κ _).1, mulS_null, Complex.zero_re]

theorem JV_one (y : ℝ) : JV α H 1 x y = 0 := by
  unfold JV Jf
  rw [show XVh α H 1 = fun _ => 0 from funext fun κ => (X_one κ _).2, mulS_null, Complex.zero_re]

/-- Segments with one edge. -/
theorem ty_one (h : PtF α H Λ x s N e q) (hJ : ∀ y, J y = 0) (hp : ∃ M : ℤ, δ + ((1:ℕ):ℝ) * (π*α) = M * π) :
    Ty α x s N e q 1 δ w J := by
  refine ⟨hp, fun i n y _ hs => ?_⟩
  obtain ⟨M, hM⟩ := hp
  have h2 : s + 2 * ((i+1:ℕ):ℝ) * (π*α) = y - δ + ((n + M : ℤ):ℝ) * (2*π) := by
    push_cast at hM ⊢
    linear_combination hs + 2 * hM
  rw [hJ, add_zero, sub_zero]
  have h3 : Lm N (fun L => e L i) (Th x (y+δ)) := ⟨Eventually.of_forall fun L => h.he L i, edge h hs⟩
  have h4 : Lm N (fun L => e L (i+1)) (Th x (y-δ)) := ⟨Eventually.of_forall fun L => h.he L (i+1), edge h h2⟩
  exact ⟨h3.congr (Eventually.of_forall fun L => (Fu_succ (h.hq L) i).symm),
    h4.congr (Eventually.of_forall fun L => (Fu_succ (h.hq L) (i+1)).symm)⟩

/-- The length D_r. -/
theorem ty_D (h : PtF α H Λ x s N e q) {r : ℕ} (h1 : 1 ≤ r) (hr : (r:ℕ∞) ≤ Λ) : Ty α x s N e q ((row α r).u + (row α r).v)
    ((row α r).σ * π * (row α r).d) (π * (row α r).c) (JD α H r x) := by
  obtain ⟨⟨m, hm⟩, ⟨k, hk⟩⟩ := phase_int α r
  refine ⟨⟨m + k, ?_⟩, fun i n y hy hs => h.lF r h1 hr i n y hy hs⟩
  unfold Step.d
  push_cast
  linear_combination π * hm + π * hk

/-- The lengths u_r and v_r. -/
theorem ty_row (hL : IsLen α Λ) (h : PtF α H Λ x s N e q) {r : ℕ} (h1 : 1 ≤ r) (hr : (r:ℕ∞) ≤ Λ) :
    Ty α x s N e q (row α r).u ((row α r).σ * π * (row α r).A) (π * (row α r).c) (JU α H r x) ∧
    Ty α x s N e q (row α r).v (-((row α r).σ * π * (row α r).c)) (π * (row α r).A) (JV α H r x) := by
  induction r, h1 using Nat.le_induction with
  | base =>
    refine ⟨ty_one h JU_one ⟨1, ?_⟩, ty_one h JV_one ⟨0, ?_⟩⟩
    · change 1 * π * (1 - α) + _ = _; push_cast; ring
    · change -(1 * π * α) + _ = _; push_cast; ring
  | succ r h1 ih =>
    have hr' : (r:ℕ∞) ≤ Λ := le_trans (by exact_mod_cast Nat.le_succ r) hr
    obtain ⟨tU, tV⟩ := ih hr'
    have tD := ty_D h h1 hr'
    have hc := hL.c_pos h1 hr'
    have hdA : π * (row α r).d ≤ π * (row α r).A :=
      mul_le_mul_of_nonneg_left (by unfold Step.d; linarith) Real.pi_pos.le
    by_cases hs : (row α r).d < (row α r).c
    · obtain ⟨⟨e1, e2, e3, e4, e5⟩, ⟨f1, f2⟩, _⟩ := nxt_sw (H := H) (V := fun _ => 0) h1 hs
      rw [e1, e2, e3, e4, e5, f1, f2, show -(row α r).σ * π * (row α r).c = -((row α r).σ * π * (row α r).c) by ring,
        show -(-(row α r).σ * π * (row α r).d) = (row α r).σ * π * (row α r).d by ring]
      exact ⟨tV.mono hdA, tD⟩
    · obtain ⟨⟨e1, e2, e3, e4, e5⟩, ⟨f1, f2⟩, _⟩ := nxt_not (H := H) (V := fun _ => 0) h1 hs
      rw [e1, e2, e3, e4, e5, f1, f2]
      exact ⟨tD, tV.mono hdA⟩

/-! ### One row -/

theorem odd_sg {F : ℝ → ℝ} (hF : ∀ z, F (-z) = -F z) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (z : ℝ) : F (σ * z) = σ * F z := by
  rcases hσ with rfl | rfl
  · rw [one_mul, one_mul]
  · rw [neg_one_mul, neg_one_mul, hF]

theorem even_sg (x : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (z : ℝ) : Th x (σ * z) = Th x z := by
  rcases hσ with rfl | rfl
  · rw [one_mul]
  · rw [neg_one_mul, Th_even]

theorem abs_sg {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (z : ℝ) : |σ * z| = |z| := by
  rcases hσ with rfl | rfl
  · rw [one_mul]
  · rw [neg_one_mul, abs_neg]

theorem EV_eq (r : ℕ) (y : ℝ) : EV α H V r x y = Ee α V (JV α H r x) (-((row α r).σ * π * (row α r).c)) y := by
  unfold EV Ee; rw [sub_neg_eq_add, ← sub_eq_add_neg]

/-- One row of the recursion. -/
theorem row_step (hL : IsLen α Λ) (h : PtF α H Λ x s N e q) {r : ℕ} (h1 : 1 ≤ r) (hr : (r:ℕ∞) ≤ Λ)
    (cU : TC α s N e q (row α r).u ((row α r).σ * π * (row α r).A) (π * (row α r).c) (gaU α H r x))
    (cV : TC α s N e q (row α r).v (-((row α r).σ * π * (row α r).c)) (π * (row α r).A) (gaV α H r x))
    {i : ℕ} {n : ℤ} {y : ℝ} (hy0 : y ≠ 0) (hy : |y| < π * (row α r).c)
    (hs : s + 2 * i * (π*α) = y + (row α r).σ * π * (row α r).d + n * (2*π)) :
    (((row α r).u ≠ 1 → 0 ≤ gU α H r x |y|) ∧ ((row α r).v ≠ 1 → 0 ≤ gV α H r x |y|)) ∧
    (((row α r).u ≠ 1 → 0 < gU α H r x |y|) → ((row α r).v ≠ 1 → 0 < gV α H r x |y|) →
      ((0 < (row α r).σ * y → Small N e q i (i + (row α r).u) (i + ((row α r).u + (row α r).v)) (gU α H r x |y|) (gV α H r x |y|)) ∧
        ((row α r).σ * y < 0 → Small N e q i (i + (row α r).v) (i + ((row α r).u + (row α r).v)) (gV α H r x |y|) (gU α H r x |y|))) ∧
      Lm N (fun L => Fu (e L) (q L) (i+1) (i + ((row α r).u + (row α r).v))) (gaD α H r x |y|) ∧
      (∀ (V : ℝ → ℝ) (κ : ℕ → ℝ), (∀ l : ℕ, Tendsto (fun L => lg (N L) (q L l) - κ L) atTop (𝓝 (V (s + (2 * l - 1) * (π*α))))) →
        (∀ (s : ℝ) (m : ℤ), V (s + m * (2*π)) = V s) →
        (0 < (row α r).σ * y → (0 ≤ ED α H V r x y → EU α H V r x (y - (row α r).σ * π * (row α r).c) = 0) ∧
          (ED α H V r x y ≤ 0 → EV α H V r x (y - (row α r).σ * π * (row α r).A) = 0)) ∧
        ((row α r).σ * y < 0 → (0 ≤ ED α H V r x y → EV α H V r x (y + (row α r).σ * π * (row α r).A) = 0) ∧
          (ED α H V r x y ≤ 0 → EU α H V r x (y + (row α r).σ * π * (row α r).c) = 0)))) := by
  obtain ⟨tU, tV⟩ := ty_row hL h h1 hr
  have tD := ty_D h h1 hr
  have hσ := sg_cases α r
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
    have b1 : |y + (row α r).σ * π * (row α r).A| = π * (row α r).A - |y| := by rw [z1, abs_sg hσ, aV]
    have b2 : |y + (row α r).σ * π * (row α r).c| = π * (row α r).c - |y| := by rw [z2, abs_sg hσ, aU]
    have j0 : JD α H r x y = -((row α r).σ * JD α H r x |y|) := by
      conv_lhs => rw [ey, odd_sg oD hσ, oD, mul_neg]
    have j1 : JV α H r x (y + (row α r).σ * π * (row α r).A) = (row α r).σ * JV α H r x (π * (row α r).A - |y|) := by
      rw [z1, odd_sg oV hσ]
    have j2 : JU α H r x (y + (row α r).σ * π * (row α r).c) = (row α r).σ * JU α H r x (π * (row α r).c - |y|) := by
      rw [z2, odd_sg oU hσ]
    have j3 : Th x (y + (row α r).σ * π * (row α r).c + (row α r).σ * π * (row α r).A) =
      Th x (π * ((row α r).A + (row α r).c) - |y|) := by rw [z3, even_sg x hσ]
    rw [Nat.add_comm (row α r).u (row α r).v] at tD ⊢
    obtain ⟨⟨s1, s2⟩, s3⟩ := step h tV tU tD cV cU pv pu (y1 := y + (row α r).σ * π * (row α r).A)
      (y2 := y + (row α r).σ * π * (row α r).c) (g1 := gV α H r x |y|) (g2 := gU α H r x |y|)
      hy (by rw [b1]; linarith) (by rw [b2]; linarith) (by unfold Step.d; ring) (by unfold Step.d; ring) (by ring) hs
      (by rw [b1, j0, j2, j3]; unfold gV; ring) (by rw [b2, j0, j1, j3]; unfold gU; ring)
    refine ⟨⟨s2, s1⟩, fun q1 q2 => ?_⟩
    obtain ⟨s6, s4, s5⟩ := s3 q2 q1
    refine ⟨⟨fun h3 => absurd h3 (not_lt.2 h2.le), fun _ => s6⟩, ?_, fun V κ hq hV => ⟨fun h3 => absurd h3 (not_lt.2 h2.le), fun _ => ?_⟩⟩
    · rw [j1, j2, j3] at s4
      convert s4 using 1
      unfold gaD; ring
    · rw [EV_eq]
      exact s5 V κ hq hV
  · -- the left segment has length u_r and the offset y - σπc
    have ey : y = (row α r).σ * |y| := by
      rcases hσ with h3 | h3 <;> rw [h3] at h2 ⊢
      · rw [abs_of_pos (by linarith)]; ring
      · rw [abs_of_neg (by linarith)]; ring
    have z1 : y - (row α r).σ * π * (row α r).c = (row α r).σ * -(π * (row α r).c - |y|) := by linear_combination ey
    have z2 : y - (row α r).σ * π * (row α r).A = (row α r).σ * -(π * (row α r).A - |y|) := by linear_combination ey
    have z3 : y - (row α r).σ * π * (row α r).A + -((row α r).σ * π * (row α r).c) =
      (row α r).σ * -(π * ((row α r).A + (row α r).c) - |y|) := by linear_combination ey
    have b1 : |y - (row α r).σ * π * (row α r).c| = π * (row α r).c - |y| := by rw [z1, abs_sg hσ, abs_neg, aU]
    have b2 : |y - (row α r).σ * π * (row α r).A| = π * (row α r).A - |y| := by rw [z2, abs_sg hσ, abs_neg, aV]
    have j0 : JD α H r x y = (row α r).σ * JD α H r x |y| := by
      conv_lhs => rw [ey, odd_sg oD hσ]
    have j1 : JU α H r x (y - (row α r).σ * π * (row α r).c) =
        -((row α r).σ * JU α H r x (π * (row α r).c - |y|)) := by rw [z1, odd_sg oU hσ, oU, mul_neg]
    have j2 : JV α H r x (y - (row α r).σ * π * (row α r).A) =
        -((row α r).σ * JV α H r x (π * (row α r).A - |y|)) := by rw [z2, odd_sg oV hσ, oV, mul_neg]
    have j3 : Th x (y - (row α r).σ * π * (row α r).A + -((row α r).σ * π * (row α r).c)) =
      Th x (π * ((row α r).A + (row α r).c) - |y|) := by rw [z3, even_sg x hσ, Th_even]
    obtain ⟨s1, s3⟩ := step h tU tV tD cU cV pu pv (y1 := y - (row α r).σ * π * (row α r).c)
      (y2 := y - (row α r).σ * π * (row α r).A) (g1 := gU α H r x |y|) (g2 := gV α H r x |y|)
      hy (by rw [b1]; linarith) (by rw [b2]; linarith) (by unfold Step.d; ring) (by unfold Step.d; ring) (by ring) hs
      (by rw [b1, j0, j2, j3]; unfold gU; ring) (by rw [b2, j0, j1, j3]; unfold gV; ring)
    refine ⟨s1, fun q1 q2 => ?_⟩
    obtain ⟨s6, s4, s5⟩ := s3 q1 q2
    refine ⟨⟨fun _ => s6, fun h3 => absurd h3 (not_lt.2 h2.le)⟩, ?_, fun V κ hq hV => ⟨fun _ => ?_, fun h3 => absurd h3 (not_lt.2 h2.le)⟩⟩
    · rw [j1, j2, j3] at s4
      convert s4 using 1
      unfold gaD; ring
    · rw [EV_eq]
      exact s5 V κ hq hV

/-! ### The recursion -/

/-- The exponents of C at the lengths u_r and v_r of the rows r ≤ R. -/
theorem tc_row (hL : IsLen α Λ) (h : PtF α H Λ x s N e q) {R : ℕ} (hP : Pos α H R x s) {r : ℕ} (h1 : 1 ≤ r)
    (h2 : r ≤ R) (hr : (r:ℕ∞) ≤ Λ) :
    TC α s N e q (row α r).u ((row α r).σ * π * (row α r).A) (π * (row α r).c) (gaU α H r x) ∧
    TC α s N e q (row α r).v (-((row α r).σ * π * (row α r).c)) (π * (row α r).A) (gaV α H r x) := by
  induction r, h1 using Nat.le_induction with
  | base => exact ⟨fun _ _ _ _ _ hm => absurd rfl hm, fun _ _ _ _ _ hm => absurd rfl hm⟩
  | succ r h1 ih =>
    have hr' : (r:ℕ∞) ≤ Λ := le_trans (by exact_mod_cast Nat.le_succ r) hr
    obtain ⟨cU, cV⟩ := ih (by omega) hr'
    have cD : TC α s N e q ((row α r).u + (row α r).v) ((row α r).σ * π * (row α r).d) (π * (row α r).c)
        (gaD α H r x) := fun i n y hy hs _ => by
      obtain ⟨g0, g1, g2⟩ := hP r h1 (by omega) i n y hy hs
      exact ((row_step hL h h1 hr' cU cV g0 hy hs).2 g1 g2).2.1
    have hc := hL.c_pos h1 hr'
    have hdA : π * (row α r).d ≤ π * (row α r).A :=
      mul_le_mul_of_nonneg_left (by unfold Step.d; linarith) Real.pi_pos.le
    by_cases hs : (row α r).d < (row α r).c
    · obtain ⟨⟨e1, e2, e3, e4, e5⟩, _, _, ⟨f1, f2⟩, _⟩ := nxt_sw (H := H) (V := fun _ => 0) h1 hs
      rw [e1, e2, e3, e4, e5, f1, f2, show -(row α r).σ * π * (row α r).c = -((row α r).σ * π * (row α r).c) by ring,
        show -(-(row α r).σ * π * (row α r).d) = (row α r).σ * π * (row α r).d by ring]
      exact ⟨cV.mono hdA, cD⟩
    · obtain ⟨⟨e1, e2, e3, e4, e5⟩, _, _, ⟨f1, f2⟩, _⟩ := nxt_not (H := H) (V := fun _ => 0) h1 hs
      rw [e1, e2, e3, e4, e5, f1, f2]
      exact ⟨cD, cV.mono hdA⟩

end Ptw

/-! ### The two results -/

variable {α x s : ℝ} {Λ : ℕ∞} {H : ℕ → ℝ → ℝ} {V : ℝ → ℝ} {N κ : ℕ → ℝ} {e q : ℕ → ℕ → ℂ}

/-- **Step 1.**  If the gaps are positive in the rows before R, then those of row R are nonnegative. -/
theorem gaps_nonneg (hL : IsLen α Λ) (h : PtF α H Λ x s N e q) {R : ℕ} (hR : 1 ≤ R) (hΛ : (R:ℕ∞) ≤ Λ) (hP : Pos α H R x s) {y : ℝ}
    (hy0 : y ≠ 0) (hy : |y| < π * (row α R).c) (hs : s = y + (row α R).σ * π * (row α R).d) :
    ((row α R).u ≠ 1 → 0 ≤ gU α H R x |y|) ∧ ((row α R).v ≠ 1 → 0 ≤ gV α H R x |y|) := by
  obtain ⟨cU, cV⟩ := Ptw.tc_row hL h hP hR le_rfl hΛ
  exact (Ptw.row_step hL h hR hΛ cU cV (i := 0) (n := 0) hy0 hy (by rw [hs]; push_cast; ring)).1

/-- **Step 4.**  Suppose that the gaps are positive in the rows up to R.  The limits of [Z] are ED(y) at the segment of length D_R
and EU, EV at its two children.  If ED ≥ 0 the one of the left child vanishes, if ED ≤ 0 that of the right child.  The left child
has length u_R if σy > 0 and length v_R if σy < 0. -/
theorem gaps_E (hL : IsLen α Λ) (h : PtL α H Λ V x s N κ e q) {R : ℕ} (hR : 1 ≤ R) (hΛ : (R:ℕ∞) ≤ Λ) (hP : Pos α H (R+1) x s) {y : ℝ}
    (hy0 : y ≠ 0) (hy : |y| < π * (row α R).c) (hs : s = y + (row α R).σ * π * (row α R).d)
    (hV : ∀ (s : ℝ) (m : ℤ), V (s + m * (2*π)) = V s) :
    (0 < (row α R).σ * y → (0 ≤ ED α H V R x y → EU α H V R x (y - (row α R).σ * π * (row α R).c) = 0) ∧
      (ED α H V R x y ≤ 0 → EV α H V R x (y - (row α R).σ * π * (row α R).A) = 0)) ∧
    ((row α R).σ * y < 0 → (0 ≤ ED α H V R x y → EV α H V R x (y + (row α R).σ * π * (row α R).A) = 0) ∧
      (ED α H V R x y ≤ 0 → EU α H V R x (y + (row α R).σ * π * (row α R).c) = 0)) := by
  obtain ⟨cU, cV⟩ := Ptw.tc_row hL h.toPtF hP hR (Nat.le_succ R) hΛ
  have hs' : s + 2 * ((0:ℕ):ℝ) * (π*α) = y + (row α R).σ * π * (row α R).d + ((0:ℤ):ℝ) * (2*π) := by
    rw [hs]; push_cast; ring
  obtain ⟨_, g1, g2⟩ := hP R hR (Nat.lt_succ_self R) 0 0 y hy hs'
  exact ((Ptw.row_step hL h.toPtF hR hΛ cU cV hy0 hy hs').2 g1 g2).2.2 V κ h.lq hV

/-- If the gaps are positive in the rows up to R, then at the segment (0,D_R) the quantities a_L, a_R and ξ of its two children
vanish or have the exponents -g_U, -g_V and -(g_U+g_V), and C has the exponent γ_{D_R}(|y|).  The left child has length u_R if
σy > 0 and length v_R if σy < 0. -/
theorem gaps_small (hL : IsLen α Λ) (h : PtF α H Λ x s N e q) {R : ℕ} (hR : 1 ≤ R) (hΛ : (R:ℕ∞) ≤ Λ) (hP : Pos α H (R+1) x s)
    {y : ℝ} (hy0 : y ≠ 0) (hy : |y| < π * (row α R).c) (hs : s = y + (row α R).σ * π * (row α R).d) :
    ((0 < (row α R).σ * y → Ptw.Small N e q 0 (row α R).u ((row α R).u + (row α R).v) (gU α H R x |y|) (gV α H R x |y|)) ∧
      ((row α R).σ * y < 0 → Ptw.Small N e q 0 (row α R).v ((row α R).u + (row α R).v) (gV α H R x |y|) (gU α H R x |y|))) ∧
    Lm N (fun L => Fu (e L) (q L) 1 ((row α R).u + (row α R).v)) (gaD α H R x |y|) := by
  obtain ⟨cU, cV⟩ := Ptw.tc_row hL h hP hR (Nat.le_succ R) hΛ
  have hs' : s + 2 * ((0:ℕ):ℝ) * (π*α) = y + (row α R).σ * π * (row α R).d + ((0:ℤ):ℝ) * (2*π) := by
    rw [hs]; push_cast; ring
  obtain ⟨_, g1, g2⟩ := hP R hR (Nat.lt_succ_self R) 0 0 y hy hs'
  have h1 := (Ptw.row_step hL h hR hΛ cU cV hy0 hy hs').2 g1 g2
  simp only [Nat.zero_add] at h1
  exact ⟨h1.1, h1.2.1⟩

#print axioms gaps_nonneg
#print axioms gaps_small
#print axioms gaps_E
end XXZ.AnnalsGibbs.TBA.Ang
end
