import AnnalsGibbs.ClaudeTBATruncE
import AnnalsGibbs.ClaudeTBATruncG
import AnnalsGibbs.ClaudeTBAGapC4

/-!
The arcs of the rows for Δ < 1 on the common contours (13b_precision.tex:90-188 and 259-263; Lemma 4.4).

At a row with A > c the arcs [-v,0], [0,u], [u,u+v] and [-v,u+v] have end edges that are strictly closer to π than the edges
between them, also after a shift of the height by less than π min(c,d), d = A - c.  The two complementary arcs of the last pair at
a rational angle have the same property for shifts below πc.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Trunc
open Seg Lim Axis Raw Plane

variable {α : ℝ} {J : ℕ}

/-- At the point w both end edges of the arc (τ,i,k) are strictly closer to π than the edges between them. -/
def Closer (t : ℝ) (q : ℂ × ℕ × ℕ) (w : ℂ) : Prop := ∀ l, q.2.1 < l → l < q.2.2 →
  dpi ((w + q.1).im + 2*q.2.1*t) < dpi ((w + q.1).im + 2*l*t) ∧ dpi ((w + q.1).im + 2*q.2.2*t) < dpi ((w + q.1).im + 2*l*t)

/-- The shift of an ordinary row: the vertex 0 of the row has the index v, the first edge has the height -(t_u + 2va). -/
def rowTau (α : ℝ) (j : ℕ) : ℂ := (-(tU α j + 2 * (row α j).v * (π*α)) : ℝ) * Complex.I

/-- The shift of the last pair: the first edge has the height -t_u. -/
def lastTau (α : ℝ) (j : ℕ) : ℂ := (-tU α j : ℝ) * Complex.I

/-- The four arcs [0,u], [-v,0], [-v,u+v] and [u,u+v] of an ordinary row. -/
def rowArcs (α : ℝ) (j : ℕ) : Finset (ℂ × ℕ × ℕ) :=
  {(rowTau α j, (row α j).v, (row α j).u + (row α j).v), (rowTau α j, 0, (row α j).v),
    (rowTau α j, 0, (row α j).u + 2 * (row α j).v),
    (rowTau α j, (row α j).u + (row α j).v, (row α j).u + 2 * (row α j).v)}

/-- The shift of the second type V of the last pair, whose arc starts at the edge u. -/
def lastTauV (α : ℝ) (j : ℕ) : ℂ := (-tU α j + 2 * (row α j).u * (π*α) : ℝ) * Complex.I

/-- The complementary arcs [0,u], [u,s] of the first type U of the last pair, and [u,s], [s,s+u] of the second type V, s = u+v. -/
def lastArcs (α : ℝ) (j : ℕ) : Finset (ℂ × ℕ × ℕ) :=
  {(lastTau α j, 0, (row α j).u), (lastTau α j, (row α j).u, (row α j).u + (row α j).v),
    (lastTauV α j, 0, (row α j).v), (lastTauV α j, (row α j).v, (row α j).v + (row α j).u)}

/-- The edges strictly inside the arc [0,u] have a distance at least π(A + 2c) from π. -/
theorem inside_u (h : Adm α J) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) {k : ℕ} (h3 : 0 < k) (h4 : k < (row α j).u) :
    π * ((row α j).A + 2 * (row α j).c) ≤ dpi (-tU α j + 2 * k * (π*α)) := by
  have hA := h.arc j h1 h2
  have hc := (h.inv j h2).c_pos
  have hA0 := hc.trans_le (h.inv j h2).c_le
  obtain ⟨n, hn⟩ := hA.Xrep k h4.le
  have h5 := hA.Xin k h3 h4
  have h6 : |-(row α j).σ * (XY α j).1 k| ≤ 1 - (row α j).A - 2 * (row α j).c := by
    have h7 : |-(row α j).σ| = 1 := by rcases sg_cases α j with h | h <;> rw [h] <;> simp
    rw [abs_mul, h7, one_mul]; exact h5
  have e : -tU α j + 2 * k * (π*α) = π * (-(row α j).σ * (XY α j).1 k) + 2 * π * ((n : ℤ) : ℝ) := by
    unfold tU; linear_combination π * hn
  rw [e, dpi_eq (h6.trans (by linarith))]
  exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le

/-- After u steps the edge -t_u is reflected to t_u. -/
theorem reflect_u (α : ℝ) (j k : ℕ) : ∃ n : ℤ,
    -tU α j + 2 * ((row α j).u + k : ℕ) * (π*α) = tU α j + 2 * k * (π*α) + 2 * π * n := by
  obtain ⟨⟨m, p⟩, _⟩ := phase_int α j
  refine ⟨m - 1, ?_⟩
  unfold tU; push_cast; linear_combination (2 * π) * p

/-- **The distances of the edges of an ordinary row from π** (Lemma 4.4).  The first and the last of the edges -v, …, u+v have the
distance π|A - 2c|, the edges 0 and u have the distance πA, and all others at least π(A + 2c). -/
theorem row_dist (h : Adm α J) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) (hd : 0 < (row α j).d) {θ : ℕ → ℝ}
    (hθ : ∀ l : ℕ, θ l = -(tU α j + 2 * (row α j).v * (π*α)) + 2 * l * (π*α)) :
    dpi (θ 0) = π * |(row α j).A - 2 * (row α j).c| ∧ dpi (θ (row α j).v) = π * (row α j).A ∧
    dpi (θ ((row α j).u + (row α j).v)) = π * (row α j).A ∧
    dpi (θ ((row α j).u + 2 * (row α j).v)) = π * |(row α j).A - 2 * (row α j).c| ∧
    ∀ l, 0 < l → l < (row α j).u + 2 * (row α j).v → l ≠ (row α j).v → l ≠ (row α j).u + (row α j).v →
      π * ((row α j).A + 2 * (row α j).c) ≤ dpi (θ l) := by
  obtain ⟨_, a2, a3, a4, a5⟩ := first_closer h h1 h2 hd
  have e1 : ∀ k : ℕ, θ ((row α j).v + k) = -tU α j + 2 * k * (π*α) := fun k => by rw [hθ]; push_cast; ring
  have e2 : ∀ k : ℕ, dpi (θ ((row α j).u + (row α j).v + k)) = dpi (tU α j + 2 * k * (π*α)) := fun k => by
    obtain ⟨n, hn⟩ := reflect_u α j k
    rw [show (row α j).u + (row α j).v + k = (row α j).v + ((row α j).u + k) by ring, e1, hn, dpi_shift]
  have e3 : ∀ k : ℕ, k ≤ (row α j).v → dpi (θ ((row α j).v - k)) = dpi (tU α j + 2 * k * (π*α)) := fun k hk => by
    rw [hθ, Nat.cast_sub hk, ← dpi_neg]; congr 1; ring
  refine ⟨?_, ?_, ?_, ?_, fun l l1 l2 l3 l4 => ?_⟩
  · have := e3 _ le_rfl
    rwa [Nat.sub_self, a3] at this
  · have := e3 0 (Nat.zero_le _)
    rwa [Nat.sub_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero, a2] at this
  · have := e2 0
    rwa [add_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero, a2] at this
  · have := e2 (row α j).v
    rwa [a3, show (row α j).u + (row α j).v + (row α j).v = (row α j).u + 2 * (row α j).v by ring] at this
  · rcases lt_trichotomy l (row α j).v with h3 | h3 | h3
    · have := e3 ((row α j).v - l) (Nat.sub_le _ _)
      rw [Nat.sub_sub_self h3.le] at this
      rw [this]; exact a5 _ (by omega) (by omega)
    · exact absurd h3 l3
    · rcases lt_trichotomy l ((row α j).u + (row α j).v) with h5 | h5 | h5
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h3
        rw [show (row α j).v + k + 1 = (row α j).v + (k+1) by ring, e1]
        exact inside_u h h1 h2 (by omega) (by omega)
      · exact absurd h5 l4
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h5
        rw [show (row α j).u + (row α j).v + k + 1 = (row α j).u + (row α j).v + (k+1) by ring, e2]
        exact a5 _ (by omega) (by omega)

/-- A shift of the height by y changes the distances from π by at most |y|. -/
theorem closer_shift {t y : ℝ} {τ w : ℂ} {i k : ℕ} {D D' : ℝ} (hy : w.im = y) (h1 : dpi (τ.im + 2*i*t) ≤ D)
    (h2 : dpi (τ.im + 2*k*t) ≤ D) (h3 : ∀ l : ℕ, i < l → l < k → D' ≤ dpi (τ.im + 2*l*t)) (hD : 2 * |y| < D' - D) :
    Closer t (τ, i, k) w := by
  have a1 : ∀ m : ℕ, dpi ((w + τ).im + 2*m*t) ≤ dpi (τ.im + 2*m*t) + |y| := fun m => by
    have := Ang.dpi_add_le (τ.im + 2*m*t) y
    rwa [show τ.im + 2*m*t + y = (w + τ).im + 2*m*t by rw [Complex.add_im, hy]; ring] at this
  have a2 : ∀ m : ℕ, dpi (τ.im + 2*m*t) ≤ dpi ((w + τ).im + 2*m*t) + |y| := fun m => by
    have := Ang.dpi_add_le ((w + τ).im + 2*m*t) (-y)
    rwa [abs_neg, show (w + τ).im + 2*m*t + -y = τ.im + 2*m*t by rw [Complex.add_im, hy]; ring] at this
  intro l h4 h5
  have b1 := a1 i
  have b2 := a1 k
  have b3 := a2 l
  have b4 := h3 l h4 h5
  exact ⟨by simp only; linarith, by simp only; linarith⟩

/-- **The arcs of an ordinary row** (13b_precision.tex:259-263, Lemma 4.4).  If |Im w| < π min(c,d), d = A - c, the end edges of
each of the arcs [0,u], [-v,0], [-v,u+v] and [u,u+v] are strictly closer to π than the edges between them. -/
theorem closer_row (h : Adm α J) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) (hd : 0 < (row α j).d) {w : ℂ}
    (hw : |w.im| < π * min (row α j).c (row α j).d) : ∀ q ∈ rowArcs α j, Closer (π*α) q w := by
  have hπ := Real.pi_pos
  have hc := (h.inv j h2).c_pos
  have hd1 : (row α j).d = (row α j).A - (row α j).c := rfl
  have w1 : |w.im| < π * (row α j).c := hw.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hπ.le)
  have w2 : |w.im| < π * ((row α j).A - (row α j).c) := by
    rw [← hd1]; exact hw.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hπ.le)
  have hθ : ∀ l : ℕ, (rowTau α j).im + 2*l*(π*α) = -(tU α j + 2 * (row α j).v * (π*α)) + 2 * l * (π*α) := fun l => by
    simp [rowTau]
  obtain ⟨a1, a2, a3, a4, a5⟩ := row_dist h h1 h2 hd (θ := fun l : ℕ => (rowTau α j).im + 2*l*(π*α)) hθ
  beta_reduce at a1 a2 a3 a4 a5
  have hu := u_pos α j h1
  have hv := (h.inv j h2).v_pos
  -- |A - 2c| < A
  have b1 : π * |(row α j).A - 2 * (row α j).c| ≤ π * (row α j).A :=
    mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hπ.le
  have b2 : 2 * |w.im| < π * (row α j).A - π * |(row α j).A - 2 * (row α j).c| := by
    rcases abs_cases ((row α j).A - 2 * (row α j).c) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [h3] <;> nlinarith
  have b3 : 2 * |w.im| < π * ((row α j).A + 2 * (row α j).c) - π * (row α j).A := by nlinarith
  intro q hq
  simp only [rowArcs, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact closer_shift rfl a2.le a3.le (fun l h3 h4 => a5 l (by omega) (by omega) (by omega) (by omega)) b3
  · exact closer_shift rfl (a1.le.trans b1) a2.le (fun l h3 h4 => a5 l (by omega) (by omega) (by omega) (by omega)) b3
  · refine closer_shift rfl a1.le a4.le (fun l h3 h4 => ?_) b2
    by_cases h5 : l = (row α j).v
    · rw [h5]; exact a2.ge
    by_cases h6 : l = (row α j).u + (row α j).v
    · rw [h6]; exact a3.ge
    exact le_trans (by nlinarith) (a5 l h3 h4 h5 h6)
  · exact closer_shift rfl a3.le (a4.le.trans b1) (fun l h3 h4 => a5 l (by omega) (by omega) (by omega) (by omega)) b3

/-- **The distances of the edges of the last pair from π** (Lemma 4.4): the edges 0, u, s = u+v and s+u have the distance
πc = π/s, and the edges between them at least 3πc.  The heights are periodic with the period s. -/
theorem last_dist (h : Complete α J) :
    (∀ l : ℕ, l = 0 ∨ l = (row α J).u ∨ l = (row α J).u + (row α J).v ∨ l = (row α J).u + (row α J).v + (row α J).u →
      dpi (-tU α J + 2 * l * (π*α)) = π * (row α J).c) ∧
    ∀ l : ℕ, 0 < l → l < (row α J).u + (row α J).v + (row α J).u → l ≠ (row α J).u → l ≠ (row α J).u + (row α J).v →
      π * (3 * (row α J).c) ≤ dpi (-tU α J + 2 * l * (π*α)) := by
  have hπ := Real.pi_pos
  have h1 := h.one_le
  have hle := h.toAdm.inv J le_rfl
  have hc := hle.c_pos
  have hA : (row α J).A = (row α J).c := sub_eq_zero.1 h.d_last
  have hY := h.toAdm.arc J h1 le_rfl
  obtain ⟨⟨m1, p1⟩, ⟨m2, p2⟩⟩ := phase_int α J
  have hA1 : (row α J).A ≤ 1 := by
    have := hY.A_lt hle (u_pos α J h1)
    linarith
  have a0 : dpi (tU α J) = π * (row α J).c := by rw [← hA]; exact dpi_tie (hA ▸ hc.le) hA1 (sg_cases α J)
  have a1 : ∀ k : ℕ, dpi (-tU α J + 2 * ((row α J).u + k : ℕ) * (π*α)) = dpi (tU α J + 2 * k * (π*α)) := fun k => by
    obtain ⟨n, hn⟩ := reflect_u α J k
    rw [hn, dpi_shift]
  have a2 : ∀ k : ℕ, dpi (-tU α J + 2 * ((row α J).u + (row α J).v + k : ℕ) * (π*α)) =
      dpi (-tU α J + 2 * k * (π*α)) := fun k => by
    rw [show -tU α J + 2 * ((row α J).u + (row α J).v + k : ℕ) * (π*α) =
      -tU α J + 2 * k * (π*α) + 2 * π * ((m1 + m2 : ℤ) : ℝ) by
        rw [hA] at p1; push_cast; linear_combination (2 * π) * p1 + (2 * π) * p2, dpi_shift]
  have b0 : dpi (-tU α J + 2 * (0:ℕ) * (π*α)) = π * (row α J).c := by
    rw [Nat.cast_zero, mul_zero, zero_mul, add_zero, dpi_neg, a0]
  have b1 : dpi (-tU α J + 2 * ((row α J).u : ℕ) * (π*α)) = π * (row α J).c := by
    have := a1 0
    rwa [add_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero, a0] at this
  have c1 : ∀ l : ℕ, 0 < l → l < (row α J).u → π * (3 * (row α J).c) ≤ dpi (-tU α J + 2 * l * (π*α)) := fun l h3 h4 => by
    have := inside_u h.toAdm h1 le_rfl h3 h4
    rw [hA] at this; linarith
  have c2 : ∀ k : ℕ, 0 < k → k < (row α J).v → π * (3 * (row α J).c) ≤ dpi (tU α J + 2 * k * (π*α)) := fun k h3 h4 => by
    obtain ⟨n, hn⟩ := hY.Yrep k h4.le
    have h5 := hY.Yin k h3 h4
    have h6 : |(row α J).σ * (XY α J).2 k| ≤ 1 - 3 * (row α J).c := by
      have h7 : |(row α J).σ| = 1 := by rcases sg_cases α J with h | h <;> rw [h] <;> simp
      rw [abs_mul, h7, one_mul]; rw [hA] at h5; linarith
    rw [show tU α J + 2 * k * (π*α) = π * ((row α J).σ * (XY α J).2 k) + 2 * π * ((n + 1 : ℤ) : ℝ) by
      unfold tU; rw [hA]; push_cast; linear_combination (π) * hn, dpi_eq (h6.trans (by linarith))]
    exact mul_le_mul_of_nonneg_left (by linarith) hπ.le
  refine ⟨?_, fun l h3 h4 h5 h6 => ?_⟩
  · rintro l (rfl | rfl | rfl | rfl)
    · exact b0
    · exact b1
    · have := a2 0
      rwa [add_zero, b0] at this
    · rw [a2, b1]
  · rcases lt_or_gt_of_ne h5 with h7 | h7
    · exact c1 l h3 h7
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h7
      rw [show (row α J).u + k + 1 = (row α J).u + (k+1) by ring] at h4 h6 ⊢
      rcases lt_or_ge (k+1) (row α J).v with h8 | h8
      · rw [a1]; exact c2 _ (by omega) h8
      · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h8
        rw [hj, ← add_assoc] at h4 h6 ⊢
        rw [a2]; exact c1 j (by omega) (by omega)

/-- **The arcs of the last pair** (Lemma 4.4), |Im w| < πc = π/s, for a rational angle: both arcs of U and both arcs of V. -/
theorem closer_last (h : Complete α J) {w : ℂ} (hw : |w.im| < π * (row α J).c) : ∀ q ∈ lastArcs α J, Closer (π*α) q w := by
  obtain ⟨a1, a2⟩ := last_dist h
  have hu := u_pos α J h.one_le
  have hv := (h.toAdm.inv J le_rfl).v_pos
  have e1 : ∀ l : ℕ, (lastTau α J).im + 2*l*(π*α) = -tU α J + 2 * l * (π*α) := fun l => by simp [lastTau]
  have e2 : ∀ l : ℕ, (lastTauV α J).im + 2*l*(π*α) = -tU α J + 2 * ((row α J).u + l : ℕ) * (π*α) := fun l => by
    simp [lastTauV]; ring
  have b : 2 * |w.im| < π * (3 * (row α J).c) - π * (row α J).c := by linarith
  intro q hq
  simp only [lastArcs, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact closer_shift rfl (by rw [e1]; exact (a1 _ (Or.inl rfl)).le) (by rw [e1]; exact (a1 _ (Or.inr (Or.inl rfl))).le)
      (fun l h3 h4 => by rw [e1]; exact a2 l (by omega) (by omega) (by omega) (by omega)) b
  · exact closer_shift rfl (by rw [e1]; exact (a1 _ (Or.inr (Or.inl rfl))).le)
      (by rw [e1]; exact (a1 _ (Or.inr (Or.inr (Or.inl rfl)))).le)
      (fun l h3 h4 => by rw [e1]; exact a2 l (by omega) (by omega) (by omega) (by omega)) b
  · exact closer_shift rfl (by rw [e2]; exact (a1 _ (Or.inr (Or.inl rfl))).le)
      (by rw [e2]; exact (a1 _ (Or.inr (Or.inr (Or.inl rfl)))).le)
      (fun l h3 h4 => by rw [e2]; exact a2 _ (by omega) (by omega) (by omega) (by omega)) b
  · exact closer_shift rfl (by rw [e2]; exact (a1 _ (Or.inr (Or.inr (Or.inl rfl)))).le)
      (by rw [e2]; exact (a1 _ (Or.inr (Or.inr (Or.inr (by ring))))).le)
      (fun l h3 h4 => by rw [e2]; exact a2 _ (by omega) (by omega) (by omega) (by omega)) b

/-! ### The lists of arcs -/

/-- The arcs of the rows 1, …, N. -/
def rowsN (α : ℝ) (N : ℕ) : Finset (ℂ × ℕ × ℕ) := (Finset.Icc 1 N).biUnion (rowArcs α)

/-- The arcs of all rows of a table with J rows: the ordinary rows 1, …, J-1 and the last pair. -/
def rowsJ (α : ℝ) (J : ℕ) : Finset (ℂ × ℕ × ℕ) := (Finset.Ico 1 J).biUnion (rowArcs α) ∪ lastArcs α J

theorem mem_rowsN {N : ℕ} {q : ℂ × ℕ × ℕ} : q ∈ rowsN α N ↔ ∃ j, (1 ≤ j ∧ j ≤ N) ∧ q ∈ rowArcs α j := by
  simp [rowsN]

theorem mem_rowsJ {q : ℂ × ℕ × ℕ} : q ∈ rowsJ α J ↔ (∃ j, (1 ≤ j ∧ j < J) ∧ q ∈ rowArcs α j) ∨ q ∈ lastArcs α J := by
  simp [rowsJ]

theorem rowArcs_spec (h : Adm α J) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) {q : ℂ × ℕ × ℕ} (hq : q ∈ rowArcs α j) :
    q.1 = rowTau α j ∧ q.2.1 < q.2.2 ∧ q.2.2 ≤ (row α j).u + 2 * (row α j).v := by
  have hu := u_pos α j h1
  have hv := (h.inv j h2).v_pos
  simp only [rowArcs, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨rfl, by simp only; omega, by simp only; omega⟩

theorem lastArcs_spec (h : Complete α J) {q : ℂ × ℕ × ℕ} (hq : q ∈ lastArcs α J) : q.1.re = 0 ∧ q.2.1 < q.2.2 := by
  have hu := u_pos α J h.one_le
  have hv := (h.toAdm.inv J le_rfl).v_pos
  simp only [lastArcs, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨by simp [lastTau, lastTauV], by simp only; omega⟩

theorem rowTau_re (α : ℝ) (j : ℕ) : (rowTau α j).re = 0 := by simp [rowTau]

/-- A shift by y with |y| ≠ dist, |y| + dist < 2π, does not bring a height to π. -/
theorem dpi_ne {x y D : ℝ} (h : dpi x = D) (h1 : |y| + D < 2 * π) (h2 : |y| ≠ D) : dpi (x + y) ≠ 0 := fun h3 => by
  have hπ := Real.pi_pos
  obtain ⟨m, hm⟩ := dpi_attained x
  obtain ⟨n, hn⟩ := dpi_attained (x + y)
  rw [h3, eq_comm, abs_eq_zero] at hn
  rw [h] at hm
  have h4 : |2 * π * ((n - m : ℤ) : ℝ) - y| = D := by
    rw [hm]; congr 1; push_cast; linarith
  have h5 : n - m = 0 := by
    have h6 := abs_sub_abs_le_abs_sub (2 * π * ((n - m : ℤ) : ℝ)) y
    rw [h4, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at h6
    have h7 : |((n - m : ℤ) : ℝ)| < 1 := by
      by_contra h8
      have := mul_le_mul_of_nonneg_left (not_lt.1 h8) (by positivity : 0 ≤ 2 * π)
      linarith
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h7)
  rw [h5, Int.cast_zero, mul_zero, zero_sub, abs_neg] at h4
  exact h2 h4

/-- If |Im w| < π min(c,d) and |Im w| ≠ π|A-2c|, none of the edges -v, …, u+v of the row has the height π. -/
theorem off_row (h : Adm α J) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) (hd : 0 < (row α j).d) {w : ℂ}
    (hw : |w.im| < π * min (row α j).c (row α j).d) (hw' : |w.im| ≠ π * |(row α j).A - 2 * (row α j).c|) {l : ℕ}
    (hl : l ≤ (row α j).u + 2 * (row α j).v) : dpi ((w + rowTau α j).im + 2*l*(π*α)) ≠ 0 := by
  have hπ := Real.pi_pos
  have hc := (h.inv j h2).c_pos
  have hd1 : (row α j).d = (row α j).A - (row α j).c := rfl
  have hA1 := (h.arc j h1 h2).A_lt (h.inv j h2) (u_pos α j h1)
  have w1 : |w.im| < π * (row α j).c := hw.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hπ.le)
  have w2 : |w.im| < π * ((row α j).A - (row α j).c) := by
    rw [← hd1]; exact hw.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hπ.le)
  obtain ⟨a1, a2, a3, a4, a5⟩ := row_dist h h1 h2 hd (θ := fun l : ℕ => (rowTau α j).im + 2*l*(π*α)) fun l => by simp [rowTau]
  beta_reduce at a1 a2 a3 a4 a5
  have e : (w + rowTau α j).im + 2*l*(π*α) = (rowTau α j).im + 2*l*(π*α) + w.im := by rw [Complex.add_im]; ring
  -- |y| + π|A-2c| < πA
  have b2 : |w.im| + π * |(row α j).A - 2 * (row α j).c| < 2 * π := by
    rcases abs_cases ((row α j).A - 2 * (row α j).c) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [h3] <;> nlinarith
  have b3 : ∀ D, π * (row α j).A ≤ D → dpi ((rowTau α j).im + 2*l*(π*α)) = D → dpi ((rowTau α j).im + 2*l*(π*α) + w.im) ≠ 0 :=
    fun D h3 h4 h5 => by
      have h6 := Ang.dpi_add_le ((rowTau α j).im + 2*l*(π*α) + w.im) (-w.im)
      rw [h5, abs_neg, add_neg_cancel_right, h4] at h6
      nlinarith
  rw [e]
  by_cases h3 : l = 0
  · rw [h3]; exact dpi_ne a1 b2 hw'
  by_cases h4 : l = (row α j).u + 2 * (row α j).v
  · rw [h4]; exact dpi_ne a4 b2 hw'
  by_cases h5 : l = (row α j).v
  · exact b3 _ le_rfl (by rw [h5]; exact a2)
  by_cases h6 : l = (row α j).u + (row α j).v
  · exact b3 _ le_rfl (by rw [h6]; exact a3)
  · exact b3 _ (le_trans (by nlinarith) (a5 l (by omega) (by omega) h5 h6)) rfl

/-! ### The common margin -/

/-- The uniform comparison of successive edges θ + 2kt, 0 ≤ k ≤ n, for a function F(θ,k,x), which is the exponent of the edge k up
to a function of θ and x: an edge closest to π exceeds every edge farther from π by some ε > 0, uniformly for x in a compact set
without 0 and for all heights shifted by at most ε.  The intervals with `adm θ n` are admitted. -/
def Uniform (t : ℝ) (adm : ℝ → ℕ → Prop) (F : ℝ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (θ : ℝ) (n : ℕ), adm θ n → ∀ S : Set ℝ, IsCompact S → (0:ℝ) ∉ S → ∃ ε, 0 < ε ∧ ∀ k₀ ≤ n, ∀ k ≤ n,
    (∀ j ≤ n, dpi (θ + 2 * k₀ * t) ≤ dpi (θ + 2 * j * t)) → dpi (θ + 2 * k₀ * t) < dpi (θ + 2 * k * t) →
      ∀ x ∈ S, ∀ y, |y| ≤ ε → ε ≤ F (θ + y) k₀ x - F (θ + y) k x

section Margin
variable {t : ℝ} {F : ℝ → ℕ → ℝ → ℝ} {adm : ℝ → ℕ → Prop}

/-- The two comparisons for the arc from the edge i to the edge i+1+m near a point. -/
theorem near_arc (hu : Uniform t adm F) {τ : ℂ} {i m : ℕ} {w₀ : ℂ} (h0 : (w₀ + τ).re ≠ 0) (hc : Closer t (τ, i, i+1+m) w₀)
    (a1 : adm ((w₀ + τ).im + 2*i*t) m) (a2 : adm ((w₀ + τ).im + 2*(i+1 : ℕ)*t) m) :
    ∃ ε, 0 < ε ∧ ∀ᶠ w in 𝓝 w₀, (w + τ).re ≠ 0 ∧ ∀ j < m,
      ε ≤ F ((w + τ).im + 2*i*t) 0 (w + τ).re - F ((w + τ).im + 2*i*t) (j+1) (w + τ).re ∧
      ε ≤ F ((w + τ).im + 2*(i+1 : ℕ)*t) m (w + τ).re - F ((w + τ).im + 2*(i+1 : ℕ)*t) j (w + τ).re := by
  -- a compact interval about Re(w₀+τ) without 0
  obtain ⟨ρ, hρ, hS⟩ : ∃ ρ > 0, (0:ℝ) ∉ closedBall (w₀ + τ).re ρ := by
    refine ⟨|(w₀ + τ).re| / 2, by positivity, fun h => ?_⟩
    rw [mem_closedBall, Real.dist_eq, zero_sub, abs_neg] at h
    have := abs_pos.2 h0
    linarith
  obtain ⟨ε₁, e1, e2⟩ := hu _ _ a1 _ (isCompact_closedBall _ _) hS
  obtain ⟨ε₂, e3, e4⟩ := hu _ _ a2 _ (isCompact_closedBall _ _) hS
  have c1 : ∀ᶠ w in 𝓝 w₀, (w + τ).re ∈ ball (w₀ + τ).re ρ :=
    (by fun_prop : Continuous fun w : ℂ => (w + τ).re).continuousAt.eventually (ball_mem_nhds _ hρ)
  have c2 : ∀ᶠ w in 𝓝 w₀, (w + τ).im ∈ ball (w₀ + τ).im (min ε₁ ε₂) :=
    (by fun_prop : Continuous fun w : ℂ => (w + τ).im).continuousAt.eventually (ball_mem_nhds _ (lt_min e1 e3))
  refine ⟨min ε₁ ε₂, lt_min e1 e3, ?_⟩
  filter_upwards [c1, c2] with w d1 d2
  have d3 := ball_subset_closedBall d1
  rw [mem_ball, Real.dist_eq] at d2
  refine ⟨fun h => hS (h ▸ d3), fun j hj => ⟨?_, ?_⟩⟩
  · have key : ∀ l : ℕ, (w₀ + τ).im + 2*i*t + 2*l*t = (w₀ + τ).im + 2*(i+l : ℕ)*t := fun l => by push_cast; ring
    have k0 : (w₀ + τ).im + 2*i*t + 2*(0:ℕ)*t = (w₀ + τ).im + 2*i*t := by simp
    have h1 := e2 0 (Nat.zero_le _) (j+1) hj (fun l hl => by
      rcases Nat.eq_zero_or_pos l with rfl | h2
      · exact le_rfl
      · rw [k0, key]; exact (hc (i+l) (by simp only; omega) (by simp only; omega)).1.le)
      (by rw [k0, key]; exact (hc (i+(j+1)) (by simp only; omega) (by simp only; omega)).1)
      _ d3 ((w + τ).im - (w₀ + τ).im) (d2.le.trans (min_le_left _ _))
    rw [show (w₀ + τ).im + 2*i*t + ((w + τ).im - (w₀ + τ).im) = (w + τ).im + 2*i*t by ring] at h1
    exact (min_le_left _ _).trans h1
  · have key : ∀ l : ℕ, (w₀ + τ).im + 2*(i+1 : ℕ)*t + 2*l*t = (w₀ + τ).im + 2*(i+1+l : ℕ)*t := fun l => by push_cast; ring
    have h1 := e4 m le_rfl j hj.le (fun l hl => by
      rcases hl.eq_or_lt with rfl | h2
      · exact le_rfl
      · rw [key, key]; exact (hc (i+1+l) (by simp only; omega) (by simp only; omega)).2.le)
      (by rw [key, key]; exact (hc (i+1+j) (by simp only; omega) (by simp only; omega)).2)
      _ d3 ((w + τ).im - (w₀ + τ).im) (d2.le.trans (min_le_right _ _))
    rw [show (w₀ + τ).im + 2*(i+1 : ℕ)*t + ((w + τ).im - (w₀ + τ).im) = (w + τ).im + 2*(i+1 : ℕ)*t by ring] at h1
    exact (min_le_right _ _).trans h1

/-- An inequality on every horizontal line almost everywhere holds almost everywhere in the plane. -/
theorem ae_plane {U : Set ℂ} (hU : MeasurableSet U) {G G' : ℂ → ℝ} (hG : Measurable G) {γ : ℝ} (h1 : ∀ w ∈ U, γ ≤ G' w)
    (h2 : ∀ y : ℝ, ∀ᵐ x : ℝ, G (x + y * Complex.I) = G' (x + y * Complex.I)) : ∀ᵐ w : ℂ, w ∈ U → γ ≤ G w := by
  have hS : MeasurableSet {w : ℂ | w ∈ U → γ ≤ G w} := by
    have e : {w : ℂ | w ∈ U → γ ≤ G w} = Uᶜ ∪ {w | γ ≤ G w} := by ext w; simp [imp_iff_not_or]
    rw [e]; exact hU.compl.union (measurableSet_le measurable_const hG)
  have hE := Complex.volume_preserving_equiv_real_prod.symm
  rw [← hE.map_eq]
  refine (ae_map_iff hE.measurable.aemeasurable hS).2 ?_
  have hS' : MeasurableSet {p : ℝ × ℝ | (Complex.measurableEquivRealProd.symm p) ∈ U →
      γ ≤ G (Complex.measurableEquivRealProd.symm p)} := hE.measurable hS
  have hsw : ∀ᵐ p : ℝ × ℝ, (Complex.measurableEquivRealProd.symm p.swap) ∈ U →
      γ ≤ G (Complex.measurableEquivRealProd.symm p.swap) := by
    refine (Measure.ae_prod_iff_ae_ae (measurable_swap hS')).2 (ae_of_all _ fun y => ?_)
    filter_upwards [h2 y] with x hx hw
    have e : Complex.measurableEquivRealProd.symm (y, x).swap = (x:ℂ) + y * Complex.I := by
      apply Complex.ext <;> simp
    rw [e] at hw ⊢
    rw [hx]; exact h1 _ hw
  have hsw' := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  have h3 := hsw'.quasiMeasurePreserving.ae hsw
  rw [Measure.volume_eq_prod]
  simpa using h3

variable {V : Circ → ℝ → ℝ} {c : ℝ → ℝ → ℝ}

/-- **The common margin for Δ < 1** (13b_precision.tex:187-188).  Let F satisfy the uniform comparison, and let F(θ,k,x) be
𝓛_{θ+2kt}(x) up to a function of θ and x, for every θ and almost every x.  For a finite list B of arcs whose end edges are
strictly closer to π than the edges between them at every point of the compact set K, x ≠ 0 on K, there are a neighbourhood U of
K and a γ > 0 such that both end edges exceed the edges between them by γ almost everywhere on U. -/
theorem margin_uniform (hV : Measurable fun q : Circ × ℝ => V q.1 q.2) (hu : Uniform t adm F)
    (hF : ∀ θ, ∀ᵐ x : ℝ, ∀ k : ℕ, F θ k x = edgePlane t V x (θ + 2*k*t) - c θ x) {B : Finset (ℂ × ℕ × ℕ)}
    (hB : ∀ q ∈ B, q.2.1 < q.2.2) {K : Set ℂ} (hK : IsCompact K) (hK0 : ∀ q ∈ B, ∀ w ∈ K, (w + q.1).re ≠ 0)
    (hc : ∀ q ∈ B, ∀ w ∈ K, Closer t q w) (ha : ∀ q ∈ B, ∀ w ∈ K, adm ((w + q.1).im + 2*q.2.1*t) (q.2.2 - q.2.1 - 1) ∧
      adm ((w + q.1).im + 2*(q.2.1+1 : ℕ)*t) (q.2.2 - q.2.1 - 1)) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ (∀ q ∈ B, ∀ w ∈ U, (w + q.1).re ≠ 0) ∧ ∃ γ > 0, ∀ q ∈ B, ∀ l, q.2.1 < l → l < q.2.2 →
      ∀ᵐ w : ℂ, w ∈ U →
        γ ≤ min (edgePlane t V (w + q.1).re ((w + q.1).im + 2*q.2.1*t)) (edgePlane t V (w + q.1).re ((w + q.1).im + 2*q.2.2*t)) -
          edgePlane t V (w + q.1).re ((w + q.1).im + 2*l*t) := by
  -- the comparison for F on a neighbourhood of K
  let P : ℂ → ℝ → Prop := fun w γ => ∀ q ∈ B, (w + q.1).re ≠ 0 ∧ ∀ j < q.2.2 - q.2.1 - 1,
    γ ≤ F ((w + q.1).im + 2*q.2.1*t) 0 (w + q.1).re - F ((w + q.1).im + 2*q.2.1*t) (j+1) (w + q.1).re ∧
    γ ≤ F ((w + q.1).im + 2*(q.2.1+1 : ℕ)*t) (q.2.2 - q.2.1 - 1) (w + q.1).re -
      F ((w + q.1).im + 2*(q.2.1+1 : ℕ)*t) j (w + q.1).re
  have hP : ∀ {w γ γ'}, γ' ≤ γ → P w γ → P w γ' := fun h h1 q hq =>
    ⟨(h1 q hq).1, fun j hj => ⟨h.trans ((h1 q hq).2 j hj).1, h.trans ((h1 q hq).2 j hj).2⟩⟩
  obtain ⟨U, g1, g2, γ, hγ, g3⟩ : ∃ U, IsOpen U ∧ K ⊆ U ∧ ∃ γ > 0, ∀ w ∈ U, P w γ := by
    refine hK.induction_on (p := fun S => ∃ U, IsOpen U ∧ S ⊆ U ∧ ∃ γ > 0, ∀ w ∈ U, P w γ)
      ⟨∅, isOpen_empty, Subset.rfl, 1, one_pos, fun w hw => absurd hw (notMem_empty w)⟩
      (fun S T h ⟨U, a1, a2, a3⟩ => ⟨U, a1, h.trans a2, a3⟩)
      (fun S T ⟨U, a1, a2, γ, a3, a4⟩ ⟨U', b1, b2, γ', b3, b4⟩ => ⟨U ∪ U', a1.union b1, union_subset_union a2 b2, min γ γ',
        lt_min a3 b3, fun w hw => hw.elim (fun h => hP (min_le_left _ _) (a4 w h)) fun h => hP (min_le_right _ _) (b4 w h)⟩)
      fun w₀ hw₀ => ?_
    have h1 : ∀ᶠ γ in 𝓝[>] (0:ℝ), ∀ᶠ w in 𝓝 w₀, P w γ := by
      have h2 : ∀ q ∈ B, ∀ᶠ γ in 𝓝[>] (0:ℝ), ∀ᶠ w in 𝓝 w₀, (w + q.1).re ≠ 0 ∧ ∀ j < q.2.2 - q.2.1 - 1,
          γ ≤ F ((w + q.1).im + 2*q.2.1*t) 0 (w + q.1).re - F ((w + q.1).im + 2*q.2.1*t) (j+1) (w + q.1).re ∧
          γ ≤ F ((w + q.1).im + 2*(q.2.1+1 : ℕ)*t) (q.2.2 - q.2.1 - 1) (w + q.1).re -
            F ((w + q.1).im + 2*(q.2.1+1 : ℕ)*t) j (w + q.1).re := fun q hq => by
        obtain ⟨b1, b2⟩ := ha q hq w₀ hw₀
        have b3 : q = (q.1, q.2.1, q.2.1 + 1 + (q.2.2 - q.2.1 - 1)) := by
          have := hB q hq
          ext1
          · rfl
          · ext1
            · rfl
            · simp only; omega
        have b4 := hc q hq w₀ hw₀
        rw [b3] at b4
        obtain ⟨ε, e1, e2⟩ := near_arc hu (hK0 q hq w₀ hw₀) b4 b1 b2
        filter_upwards [Ioc_mem_nhdsGT e1] with γ hγ
        filter_upwards [e2] with w hw
        exact ⟨hw.1, fun j hj => ⟨hγ.2.trans (hw.2 j hj).1, hγ.2.trans (hw.2 j hj).2⟩⟩
      filter_upwards [(eventually_all_finset B).2 h2] with γ hγ using (eventually_all_finset B).2 hγ
    obtain ⟨γ, h2, hγ⟩ := (h1.and self_mem_nhdsWithin).exists
    obtain ⟨U, h3, h4, h5⟩ := _root_.mem_nhds_iff.1 h2
    exact ⟨U, mem_nhdsWithin_of_mem_nhds (h4.mem_nhds h5), U, h4, Subset.rfl, γ, hγ, h3⟩
  refine ⟨U, g1, g2, fun q hq w hw => (g3 w hw q hq).1, γ, hγ, fun q hq l hl hl' => ?_⟩
  -- measurability of the exponents
  have m0 : ∀ s : ℝ, Measurable fun w : ℂ => edgePlane t V (w + q.1).re ((w + q.1).im + s) := fun s => by
    unfold edgePlane
    have m1 : ∀ u : ℝ, Measurable fun w : ℂ => V (((w + q.1).im + s + u : ℝ) : Circ) (w + q.1).re := fun u =>
      hV.comp ((coe_circ_cont.comp (by fun_prop : Continuous fun w : ℂ => (w + q.1).im + s + u)).measurable.prodMk
        (by fun_prop : Continuous fun w : ℂ => (w + q.1).re).measurable)
    have m2 : Measurable fun w : ℂ => Real.log ‖Complex.sinh ((((w + q.1).re : ℂ) + ((w + q.1).im + s : ℝ) * Complex.I) / 2)‖ :=
      Real.measurable_log.comp (by fun_prop : Continuous fun w : ℂ =>
        ‖Complex.sinh ((((w + q.1).re : ℂ) + ((w + q.1).im + s : ℝ) * Complex.I) / 2)‖).measurable
    have m3 := m1 (-t)
    simp only [← sub_eq_add_neg] at m3
    exact (m2.sub m3).sub (m1 t)
  -- the identity for F on horizontal lines
  have s0 : ∀ s y : ℝ, ∀ᵐ x : ℝ, ∀ k : ℕ, F ((x + y * Complex.I + q.1).im + s) k (x + y * Complex.I + q.1).re =
      edgePlane t V (x + y * Complex.I + q.1).re ((x + y * Complex.I + q.1).im + s + 2*k*t) -
        c ((x + y * Complex.I + q.1).im + s) (x + y * Complex.I + q.1).re := fun s y => by
    filter_upwards [(measurePreserving_add_right volume q.1.re).quasiMeasurePreserving.ae (hF (y + q.1.im + s))] with x hx k
    have e1 : ((x:ℂ) + y * Complex.I + q.1).re = x + q.1.re := by simp
    have e2 : ((x:ℂ) + y * Complex.I + q.1).im = y + q.1.im := by simp
    rw [e1, e2]; exact hx k
  obtain ⟨j, hj, hjl⟩ : ∃ j, j < q.2.2 - q.2.1 - 1 ∧ l = q.2.1 + 1 + j := ⟨l - q.2.1 - 1, by omega, by omega⟩
  have r1 := ae_plane (γ := γ) g1.measurableSet ((m0 (2*q.2.1*t)).sub (m0 (2*l*t))) (G' := fun w =>
    F ((w + q.1).im + 2*q.2.1*t) 0 (w + q.1).re - F ((w + q.1).im + 2*q.2.1*t) (j+1) (w + q.1).re)
    (fun w hw => ((g3 w hw q hq).2 j hj).1) fun y => by
      filter_upwards [s0 (2*q.2.1*t) y] with x hx
      rw [Pi.sub_apply, hx 0, hx (j+1), hjl]
      push_cast; ring_nf
  have r2 := ae_plane (γ := γ) g1.measurableSet ((m0 (2*q.2.2*t)).sub (m0 (2*l*t))) (G' := fun w =>
    F ((w + q.1).im + 2*(q.2.1+1 : ℕ)*t) (q.2.2 - q.2.1 - 1) (w + q.1).re - F ((w + q.1).im + 2*(q.2.1+1 : ℕ)*t) j (w + q.1).re)
    (fun w hw => ((g3 w hw q hq).2 j hj).2) fun y => by
      have hk : ((q.2.2 - q.2.1 - 1 : ℕ) : ℝ) = q.2.2 - q.2.1 - 1 := by
        have := hB q hq
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
      filter_upwards [s0 (2*(q.2.1+1 : ℕ)*t) y] with x hx
      rw [Pi.sub_apply, hx _, hx j, hjl, hk]
      push_cast; ring_nf
  filter_upwards [r1, r2] with w h1 h2 hw
  have h1 := h1 hw
  have h2 := h2 hw
  rw [Pi.sub_apply, le_sub_iff_add_le] at h1 h2
  rw [le_sub_iff_add_le]
  exact le_min h1 h2

end Margin

#print axioms closer_row
#print axioms closer_last
#print axioms off_row
#print axioms margin_uniform
end XXZ.AnnalsGibbs.TBA.Trunc
end
