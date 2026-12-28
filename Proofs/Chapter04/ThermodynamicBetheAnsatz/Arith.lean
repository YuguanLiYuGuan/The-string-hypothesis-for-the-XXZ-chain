import AnnalsGibbs.ClaudeTBAEdges
import AnnalsGibbs.ClaudeTBADecay

/-!
Lemma 4.4 for the table `row α` of Definition 1.1.  Edges are angles modulo 2π, a step is a
rotation by 2a = 2πα, and the arcs of the lemma are the segments between distinct edges at equal
distance from π whose interior edges lie farther from π.  They are exactly the arcs of the
recorded triples, the two triples of the last row included.
-/

noncomputable section
open Set
open scoped Real Classical

namespace XXZ.AnnalsGibbs.TBA.Plane

/-! ### Distances from π -/

theorem dpi_le (x : ℝ) (n : ℤ) : dpi x ≤ |x - π - 2 * π * n| :=
  ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact abs_nonneg _⟩ n

/-- Coordinates of an angle: x = πy modulo 2π with |y| ≤ 1. -/
theorem exists_rep (x : ℝ) : ∃ (y : ℝ) (n : ℤ), |y| ≤ 1 ∧ x = π * y + 2 * π * n := by
  have hπ := Real.pi_pos
  refine ⟨x / π - 2 * round (x / (2*π)), round (x / (2*π)), ?_, by field_simp; ring⟩
  have h := abs_sub_round (x / (2*π))
  have e : x / π - 2 * round (x / (2*π)) = 2 * (x / (2*π) - round (x / (2*π))) := by
    field_simp
  rw [e, abs_mul, abs_two]; linarith

theorem dpi_shift (x : ℝ) (n : ℤ) : dpi (x + 2 * π * n) = dpi x := by
  obtain ⟨y, m, hy, rfl⟩ := exists_rep x
  rw [dpi_eq hy, show π * y + 2 * π * m + 2 * π * n = π * y + 2 * π * ((m + n : ℤ) : ℝ) by
    push_cast; ring, dpi_eq hy]

theorem dpi_neg (x : ℝ) : dpi (-x) = dpi x := by
  obtain ⟨y, m, hy, rfl⟩ := exists_rep x
  rw [dpi_eq hy, show -(π * y + 2 * π * m) = π * (-y) + 2 * π * ((-m : ℤ) : ℝ) by push_cast; ring,
    dpi_eq (by rwa [abs_neg]), abs_neg]

/-- The infimum in the distance is attained. -/
theorem dpi_attained (x : ℝ) : ∃ n : ℤ, dpi x = |x - π - 2 * π * n| := by
  have hπ := Real.pi_pos
  obtain ⟨y, m, hy, rfl⟩ := exists_rep x
  rw [dpi_eq hy]
  have hy' := abs_le.1 hy
  rcases le_total 0 y with h | h
  · refine ⟨m, ?_⟩
    rw [show π * y + 2 * π * m - π - 2 * π * m = -(π * (1 - y)) by ring, abs_neg, abs_of_nonneg
      (mul_nonneg hπ.le (by linarith [hy'.2])), abs_of_nonneg h]
  · refine ⟨m-1, ?_⟩
    rw [show π * y + 2 * π * m - π - 2 * π * ((m - 1 : ℤ) : ℝ) = π * (1 + y) by push_cast; ring,
      abs_of_nonneg (mul_nonneg hπ.le (by linarith [hy'.1])), abs_of_nonpos h]
    ring

/-- Two edges at the same distance from π agree or are reflections of each other. -/
theorem dpi_inj {x x' : ℝ} (h : dpi x = dpi x') :
    ∃ n : ℤ, x' = x + 2 * π * n ∨ x' = -x + 2 * π * n := by
  have hπ := Real.pi_pos
  obtain ⟨y, m, hy, rfl⟩ := exists_rep x
  obtain ⟨y', m', hy', rfl⟩ := exists_rep x'
  rw [dpi_eq hy, dpi_eq hy'] at h
  have h1 : |y| = |y'| := by linarith [mul_left_cancel₀ hπ.ne' h]
  rcases abs_eq_abs.1 h1 with h2 | h2
  · exact ⟨m' - m, Or.inl (by rw [h2]; push_cast; ring)⟩
  · exact ⟨m' + m, Or.inr (by rw [h2]; push_cast; ring)⟩

/-- The distance from π of the edge π(1 - ςA). -/
theorem dpi_tie {A ς : ℝ} (h0 : 0 ≤ A) (h1 : A ≤ 1) (hς : ς = 1 ∨ ς = -1) :
    dpi (π * (1 - ς * A)) = π * A := by
  rcases hς with rfl | rfl
  · have h := dpi_eq (y := 1 - A) (abs_le.2 ⟨by linarith, by linarith⟩) 0
    rw [abs_of_nonneg (by linarith)] at h
    rw [show π * (1 - 1 * A) = π * (1 - A) + 2 * π * ((0:ℤ):ℝ) by push_cast; ring, h]; ring
  · have h := dpi_eq (y := -(1 - A)) (abs_le.2 ⟨by linarith, by linarith⟩) 1
    rw [abs_neg, abs_of_nonneg (by linarith)] at h
    rw [show π * (1 - -1 * A) = π * -(1 - A) + 2 * π * ((1:ℤ):ℝ) by push_cast; ring, h]; ring

/-! ### The lattice (4.16) -/

variable {α : ℝ} {J : ℕ} {N : ℕ∞}

/-- (4.16): the pairs (m, D) with D + σmα ∈ ℤ are the integral combinations of (u, A), (v, -c). -/
theorem lattice {j : ℕ} (hI : (row α j).Inv) (m : ℤ) (D : ℝ) :
    (∃ n : ℤ, D + (row α j).σ * m * α = n) ↔
      ∃ c e : ℤ, m = c * (row α j).u + e * (row α j).v ∧ D = c * (row α j).A - e * (row α j).c := by
  obtain ⟨⟨m1, p1⟩, ⟨m2, p2⟩⟩ := phase_int α j
  have hd := hI.det
  have hs := sg_sq α j
  constructor
  · rintro ⟨n, hn⟩
    have hsz : ∃ q : ℤ, (row α j).σ = q := by
      rcases sg_cases α j with h | h <;> rw [h]
      · exact ⟨1, by norm_num⟩
      · exact ⟨-1, by norm_num⟩
    obtain ⟨q, hq⟩ := hsz
    -- the coordinates in the basis
    have hc : ((n * (row α j).v - q * m * m2 : ℤ) : ℝ) = m * (row α j).c + (row α j).v * D := by
      push_cast; rw [← hn, ← p2, ← hq]; linear_combination (m * (row α j).c) * hs
    have he : ((q * m * m1 - n * (row α j).u : ℤ) : ℝ) = m * (row α j).A - (row α j).u * D := by
      push_cast; rw [← hn, ← p1, ← hq]; linear_combination (m * (row α j).A) * hs
    refine ⟨n * (row α j).v - q * m * m2, q * m * m1 - n * (row α j).u, ?_, ?_⟩
    · have : (m:ℝ) = ((n * (row α j).v - q * m * m2 : ℤ) : ℝ) * (row α j).u +
          ((q * m * m1 - n * (row α j).u : ℤ) : ℝ) * (row α j).v := by
        rw [hc, he]; linear_combination (-(m:ℝ)) * hd
      exact_mod_cast this
    · rw [hc, he]; linear_combination (-D) * hd
  · rintro ⟨c, e, hm, hD⟩
    have hm' : (m:ℝ) = c * (row α j).u + e * (row α j).v := by exact_mod_cast hm
    rcases sg_cases α j with h | h
    · refine ⟨c * m1 + e * m2, ?_⟩
      rw [h] at p1 p2 ⊢
      push_cast; rw [← p1, ← p2, hm', hD]; ring
    · refine ⟨-(c * m1 + e * m2), ?_⟩
      rw [h] at p1 p2 ⊢
      push_cast; rw [← p1, ← p2, hm', hD]; ring

/-- For 0 < m < u + v no lattice point has -c < D < A. -/
theorem lattice_gap {j : ℕ} (hI : (row α j).Inv) {m : ℤ} {D : ℝ} (h0 : 0 < m)
    (h1 : m < (row α j).u + (row α j).v) (h : ∃ n : ℤ, D + (row α j).σ * m * α = n) :
    D ≤ -(row α j).c ∨ (row α j).A ≤ D := by
  obtain ⟨c, e, hm, hD⟩ := (lattice hI m D).1 h
  have hc := hI.c_pos
  have hA := hc.trans_le hI.c_le
  have hv : (1:ℤ) ≤ (row α j).v := by exact_mod_cast hI.v_pos
  have hu : (0:ℤ) ≤ (row α j).u := Int.natCast_nonneg _
  rcases le_or_gt c 0 with h2 | h2
  · left
    have h3 : 0 < e := by
      by_contra h4
      have := mul_nonpos_of_nonpos_of_nonneg h2 hu
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h4) (by omega : (0:ℤ) ≤ (row α j).v)
      omega
    have h4 : (1:ℝ) ≤ e := by exact_mod_cast h3
    have h5 : (c:ℝ) ≤ 0 := by exact_mod_cast h2
    rw [hD]; nlinarith
  · rcases le_or_gt e 0 with h3 | h3
    · right
      have h4 : (1:ℝ) ≤ c := by exact_mod_cast h2
      have h5 : (e:ℝ) ≤ 0 := by exact_mod_cast h3
      rw [hD]; nlinarith
    · exfalso
      have h4 : (row α j).u ≤ c * (row α j).u := le_mul_of_one_le_left hu h2
      have h5 : ((row α j).v : ℤ) ≤ e * (row α j).v := le_mul_of_one_le_left (by omega) h3
      omega

/-- The residues in the arc of D = u + v: A ≤ D ≤ 1 - c for 0 < m < u + v if 0 ≤ D < 1. -/
theorem residue_range {j : ℕ} (hI : (row α j).Inv) {m : ℤ} {D : ℝ} (h0 : 0 < m)
    (h1 : m < (row α j).u + (row α j).v) (h : ∃ n : ℤ, D + (row α j).σ * m * α = n)
    (h2 : 0 ≤ D) (h3 : D < 1) : (row α j).A ≤ D ∧ D ≤ 1 - (row α j).c := by
  have hc := hI.c_pos
  have hA := hc.trans_le hI.c_le
  constructor
  · rcases lattice_gap hI h0 h1 h with h4 | h4
    · linarith
    · exact h4
  · obtain ⟨n, hn⟩ := h
    have h5 : ∃ n : ℤ, (D - 1) + (row α j).σ * m * α = n := ⟨n - 1, by push_cast; rw [← hn]; ring⟩
    rcases lattice_gap hI h0 h1 h5 with h4 | h4 <;> linarith

/-! ### Records -/

/-- A = {-ς m α} is a strict minimum of the residues {-ς k α}, 1 ≤ k ≤ m. -/
structure Rec (α : ℝ) (m : ℕ) (A ς : ℝ) : Prop where
  pos : 1 ≤ m
  sg : ς = 1 ∨ ς = -1
  A_pos : 0 < A
  A_lt : A < 1
  int : ∃ n : ℤ, A + ς * m * α = n
  lt : ∀ k : ℕ, 0 < k → k < m → ∀ D : ℝ, 0 ≤ D → D ≤ A → ¬ ∃ n : ℤ, D + ς * k * α = n

/-- Two residues in (0, 1) of the same number agree. -/
theorem residue_unique {A A' x : ℝ} (h1 : ∃ n : ℤ, A + x = n) (h2 : ∃ n : ℤ, A' + x = n)
    (a0 : 0 < A) (a1 : A < 1) (b0 : 0 < A') (b1 : A' < 1) : A = A' := by
  obtain ⟨n, hn⟩ := h1
  obtain ⟨n', hn'⟩ := h2
  have e : A - A' = ((n - n' : ℤ) : ℝ) := by push_cast; rw [← hn, ← hn']; ring
  have h3 : ((n - n' : ℤ) : ℝ) < 1 := by rw [← e]; linarith
  have h4 : (-1:ℝ) < ((n - n' : ℤ) : ℝ) := by rw [← e]; linarith
  have h5 : n - n' = 0 := by
    have a : n - n' < 1 := by exact_mod_cast h3
    have b : -1 < n - n' := by exact_mod_cast h4
    omega
  rw [h5] at e; simp at e; linarith

/-- The triples of row j in the form (length, remainder, sign). -/
def isU (α : ℝ) (j m : ℕ) (A ς : ℝ) : Prop := m = (row α j).u ∧ A = (row α j).A ∧ ς = (row α j).σ
def isV (α : ℝ) (j m : ℕ) (A ς : ℝ) : Prop := m = (row α j).v ∧ A = (row α j).c ∧ ς = -(row α j).σ

/-- The records shorter than u_j + v_j are the first triples of the rows up to j and the second
triple of row j. -/
theorem Rec.classify (h : Adm α J) : ∀ j, 1 ≤ j → j ≤ J → ∀ (m : ℕ) (A ς : ℝ), Rec α m A ς →
    m < (row α j).u + (row α j).v → (∃ i, 1 ≤ i ∧ i ≤ j ∧ isU α i m A ς) ∨ isV α j m A ς
  | 0 => fun h1 => absurd h1 (by norm_num)
  | 1 => fun _ _ m A ς hR hm => by
    have hm1 : m = 1 := by
      have := hR.pos
      change m < 1 + 1 at hm
      omega
    subst hm1
    have h0 := h.pos
    have h2 := h.le_half
    rcases hR.sg with hs | hs
    · left
      refine ⟨1, le_rfl, le_rfl, rfl, ?_, hs⟩
      refine residue_unique hR.int ⟨1, ?_⟩ hR.A_pos hR.A_lt (by change 0 < 1 - α; linarith)
        (by change 1 - α < 1; linarith)
      rw [hs]; change 1 - α + 1 * ((1:ℕ):ℝ) * α = _; push_cast; ring
    · right
      refine ⟨rfl, ?_, by rw [hs]; rfl⟩
      refine residue_unique hR.int ⟨0, ?_⟩ hR.A_pos hR.A_lt (by change 0 < α; linarith)
        (by change α < 1; linarith)
      rw [hs]; change α + -1 * ((1:ℕ):ℝ) * α = _; push_cast; ring
  | n+2 => fun _ h2 m A ς hR hm => by
    have ih := Rec.classify h (n+1) (by omega) (by omega) m A ς hR
    have hI := h.inv (n+1) (by omega)
    have hI2 := h.inv (n+2) h2
    have hd := h.d_pos (n+1) (by omega) (by omega)
    have hu := u_pos α (n+1) (by omega)
    have hv := hI.v_pos
    have hAc := (h.arc (n+1) (by omega) (by omega)).A_lt hI hu
    have hc := hI.c_pos
    obtain ⟨⟨m1, p1⟩, ⟨m2, p2⟩⟩ := phase_int α (n+1)
    have hd1 : (row α (n+1)).d = (row α (n+1)).A - (row α (n+1)).c := rfl
    -- the triples of the next row
    have e : row α (n+2) = (row α (n+1)).next := rfl
    have hV : isV α (n+1) m A ς → (∃ i, 1 ≤ i ∧ i ≤ n+2 ∧ isU α i m A ς) ∨ isV α (n+2) m A ς := by
      rintro ⟨a1, a2, a3⟩
      by_cases hs : (row α (n+1)).d < (row α (n+1)).c
      · left; refine ⟨n+2, by omega, le_rfl, ?_⟩
        unfold isU; rw [e, Step.next_sw _ hs]; exact ⟨a1, a2, a3⟩
      · right; unfold isV; rw [e, Step.next_not _ hs]; exact ⟨a1, a2, a3⟩
    have hD : (m = (row α (n+1)).u + (row α (n+1)).v ∧ A = (row α (n+1)).d ∧ ς = (row α (n+1)).σ) →
        (∃ i, 1 ≤ i ∧ i ≤ n+2 ∧ isU α i m A ς) ∨ isV α (n+2) m A ς := by
      rintro ⟨a1, a2, a3⟩
      by_cases hs : (row α (n+1)).d < (row α (n+1)).c
      · right; unfold isV; rw [e, Step.next_sw _ hs]; exact ⟨a1, a2, by rw [neg_neg]; exact a3⟩
      · left; refine ⟨n+2, by omega, le_rfl, ?_⟩
        unfold isU; rw [e, Step.next_not _ hs]; exact ⟨a1, a2, a3⟩
    rcases lt_trichotomy m ((row α (n+1)).u + (row α (n+1)).v) with h3 | h3 | h3
    · -- an old record
      rcases ih h3 with ⟨i, a, b, c⟩ | h4
      · exact Or.inl ⟨i, a, by omega, c⟩
      · exact hV h4
    · -- the new length
      have hsg : ς = (row α (n+1)).σ ∨ ς = -(row α (n+1)).σ := by
        rcases hR.sg with a | a <;> rcases sg_cases α (n+1) with b | b <;> rw [a, b] <;> norm_num
      have hdi : ∃ q : ℤ, (row α (n+1)).d + (row α (n+1)).σ * m * α = q := by
        refine (lattice hI m _).2 ⟨1, 1, by rw [h3]; push_cast; ring, by rw [hd1]; push_cast; ring⟩
      rcases hsg with h4 | h4
      · refine hD ⟨h3, ?_, h4⟩
        have h5 := hR.int
        rw [h4] at h5
        exact residue_unique h5 hdi hR.A_pos hR.A_lt hd (by linarith)
      · -- the opposite sign has residue 1 - d, larger than that of v
        exfalso
        obtain ⟨q, hq⟩ := hdi
        have h5 : A = 1 - (row α (n+1)).d := by
          refine residue_unique hR.int ⟨1 - q, ?_⟩ hR.A_pos hR.A_lt (by linarith) (by linarith)
          rw [h4]; push_cast; rw [← hq]; ring
        refine hR.lt (row α (n+1)).v (by omega) (by omega) (row α (n+1)).c hc.le (by linarith) ?_
        have h6 := (lattice (α := α) hI ((row α (n+1)).v : ℤ) (-(row α (n+1)).c)).2
          ⟨0, 1, by push_cast; ring, by push_cast; ring⟩
        obtain ⟨q', hq'⟩ := h6
        refine ⟨-q', ?_⟩
        rw [h4]; push_cast at hq' ⊢; rw [← hq']; ring
    · -- lengths between u + v and the next sum do not give records
      exfalso
      have hle : (row α (n+2)).u < m ∧ (row α (n+2)).v < m := by
        rw [e]
        by_cases hs : (row α (n+1)).d < (row α (n+1)).c
        · rw [Step.next_sw _ hs]; dsimp only; omega
        · rw [Step.next_not _ hs]; dsimp only; omega
      have hc2 := hI2.c_pos
      have hA2 := hc2.trans_le hI2.c_le
      have hsg : ς = (row α (n+2)).σ ∨ ς = -(row α (n+2)).σ := by
        rcases hR.sg with a | a <;> rcases sg_cases α (n+2) with b | b <;> rw [a, b] <;> norm_num
      have hm0 : (0:ℤ) < m := by have := hR.pos; omega
      have hm1 : (m:ℤ) < (row α (n+2)).u + (row α (n+2)).v := by exact_mod_cast hm
      obtain ⟨q, hq⟩ := hR.int
      rcases hsg with h4 | h4
      · have h5 := lattice_gap hI2 hm0 hm1 (D := A) ⟨q, by rw [← hq, h4]; push_cast; ring⟩
        have h6 : (row α (n+2)).A ≤ A := h5.resolve_left (by linarith [hR.A_pos])
        refine hR.lt (row α (n+2)).u (u_pos α _ (by omega)) hle.1 _ hA2.le h6 ?_
        obtain ⟨q', hq'⟩ := (phase_int α (n+2)).1
        rcases sg_cases α (n+2) with b | b
        · exact ⟨q', by rw [h4, ← hq', b]; ring⟩
        · exact ⟨-q', by rw [h4, b]; push_cast; rw [← hq', b]; ring⟩
      · have h5 := lattice_gap hI2 hm0 hm1 (D := -A) ⟨-q, by push_cast; rw [← hq, h4]; ring⟩
        have h6 : (row α (n+2)).c ≤ A := by
          rcases h5 with h5 | h5
          · linarith
          · linarith [hR.A_pos]
        refine hR.lt (row α (n+2)).v hI2.v_pos hle.2 _ hc2.le h6 ?_
        obtain ⟨q', hq'⟩ := (phase_int α (n+2)).2
        rcases sg_cases α (n+2) with b | b
        · exact ⟨-q', by rw [h4, b]; push_cast; rw [← hq', b]; ring⟩
        · exact ⟨q', by rw [h4, ← hq', b]; ring⟩


/-! ### Lemma 4.4 -/

/-- The segments of m ≥ 1 steps θ, θ + 2a, …, θ + 2ma, a = πα, between distinct edges at the same
distance from π, whose interior edges lie farther from π. -/
structure TiedArc (α θ : ℝ) (m : ℕ) : Prop where
  pos : 1 ≤ m
  tied : dpi (θ + 2 * m * (π * α)) = dpi θ
  distinct : ∀ n : ℤ, 2 * m * (π * α) ≠ 2 * π * n
  inside : ∀ k : ℕ, 0 < k → k < m → dpi θ < dpi (θ + 2 * k * (π * α))

/-- A tied arc starts at -π(1 - ςA) for a record (m, A, ς). -/
theorem TiedArc.record {θ : ℝ} {m : ℕ} (h : TiedArc α θ m) :
    ∃ A ς : ℝ, Rec α m A ς ∧ ∃ n : ℤ, θ = -(π * (1 - ς * A)) + 2 * π * n := by
  have hπ := Real.pi_pos
  -- the start in the coordinates of the lemma
  obtain ⟨A, ς, n, hς, hA0, hA1, hθ⟩ : ∃ (A ς : ℝ) (n : ℤ), (ς = 1 ∨ ς = -1) ∧ 0 ≤ A ∧ A ≤ 1 ∧
      θ = -(π * (1 - ς * A)) + 2 * π * n := by
    obtain ⟨y, n, hy, e⟩ := exists_rep θ
    have hy' := abs_le.1 hy
    rcases le_total 0 y with h1 | h1
    · exact ⟨1 - y, -1, n+1, Or.inr rfl, by linarith [hy'.2], by linarith,
        by rw [e]; push_cast; ring⟩
    · exact ⟨1 + y, 1, n, Or.inl rfl, by linarith [hy'.1], by linarith, by rw [e]; ring⟩
  have hd : dpi θ = π * A := by rw [hθ, dpi_shift, dpi_neg, dpi_tie hA0 hA1 hς]
  -- the end is the reflection of the start
  obtain ⟨q, hq⟩ : ∃ q : ℤ, θ + 2 * m * (π * α) = -θ + 2 * π * q := by
    obtain ⟨q, hq | hq⟩ := dpi_inj h.tied.symm
    · exact absurd (by linarith : 2 * m * (π * α) = 2 * π * q) (h.distinct q)
    · exact ⟨q, hq⟩
  have hς2 : ς * ς = 1 := by rcases hς with rfl | rfl <;> norm_num
  have hint0 : ς * A + m * α = ((q - 2*n + 1 : ℤ) : ℝ) := by
    have : π * (ς * A + m * α) = π * ((q - 2*n + 1 : ℤ) : ℝ) := by
      push_cast; rw [hθ] at hq; linear_combination (1/2) * hq
    exact mul_left_cancel₀ hπ.ne' this
  have hint : ∃ r : ℤ, A + ς * m * α = r := by
    rcases hς with rfl | rfl
    · exact ⟨_, by rw [← hint0]; ring⟩
    · exact ⟨-(q - 2*n + 1), by rw [Int.cast_neg, ← hint0]; ring⟩
  have hmα : ∀ r : ℤ, (m:ℝ) * α ≠ r := fun r hr => h.distinct r (by linear_combination 2 * π * hr)
  refine ⟨A, ς, ⟨h.pos, hς, lt_of_le_of_ne hA0 ?_, lt_of_le_of_ne hA1 ?_, hint, fun k h1 h2 D hD0 hD1 => ?_⟩,
    n, hθ⟩
  · intro h1
    rw [← h1, mul_zero, zero_add] at hint0
    exact hmα _ hint0
  · intro h1
    rw [h1, mul_one] at hint0
    rcases hς with rfl | rfl
    · exact hmα (q - 2*n) (by push_cast at hint0 ⊢; linarith)
    · exact hmα (q - 2*n + 2) (by push_cast at hint0 ⊢; linarith)
  · rintro ⟨r, hr⟩
    have h3 := h.inside k h1 h2
    refine absurd h3 (not_lt.2 ?_)
    rw [hd]
    -- the k-th edge has offset σπ(A - 2D)
    have h4 : |ς * (A - 2 * D)| ≤ A := by
      have h5 : |ς| = 1 := by rcases hς with rfl | rfl <;> norm_num
      rw [abs_mul, h5, one_mul]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rcases hς with rfl | rfl
    · refine (dpi_le _ (n + r - 1)).trans ?_
      rw [show θ + 2 * k * (π * α) - π - 2 * π * ((n + r - 1 : ℤ) : ℝ) = π * (1 * (A - 2 * D)) by
        rw [hθ]; push_cast; rw [← hr]; ring, abs_mul, abs_of_pos hπ]
      exact mul_le_mul_of_nonneg_left h4 hπ.le
    · refine (dpi_le _ (n - r - 1)).trans ?_
      rw [show θ + 2 * k * (π * α) - π - 2 * π * ((n - r - 1 : ℤ) : ℝ) = π * (-1 * (A - 2 * D)) by
        rw [hθ]; push_cast; rw [← hr]; ring, abs_mul, abs_of_pos hπ]
      exact mul_le_mul_of_nonneg_left h4 hπ.le

/-- The arc of a species runs from -π(1 - σA) to π(1 - σA). -/
theorem Species.Data.tiedArc {i : Species} (hi : Species.Data α i) (n : ℤ) :
    TiedArc α (-(π * (1 - i.sg α * i.wid α)) + 2 * π * n) (i.len α) := by
  have hπ := Real.pi_pos
  obtain ⟨m, hm⟩ := i.phase_int (α := α)
  have hθ : dpi (-(π * (1 - i.sg α * i.wid α)) + 2 * π * n) = π * i.wid α := by
    rw [dpi_shift, dpi_neg, dpi_tie hi.wid_pos.le hi.wid_lt.le i.sg_cases]
  have hu : π * (1 - i.sg α * i.wid α) = m * π + i.len α * (π * α) := by
    rw [← hm]; unfold Species.phase; ring
  refine ⟨hi.len_pos, ?_, fun q hq => ?_, fun k h1 h2 => ?_⟩
  · rw [dpi_shift, dpi_neg]
    rw [show -(π * (1 - i.sg α * i.wid α)) + 2 * π * n + 2 * (i.len α) * (π * α) =
      π * (1 - i.sg α * i.wid α) + 2 * π * ((n - m : ℤ) : ℝ) by
        push_cast; linear_combination (-2) * hu, dpi_shift]
  · -- σA would be an integer
    have h1 : i.sg α * i.wid α = ((1 - m - q : ℤ) : ℝ) := by
      have : π * (i.sg α * i.wid α) = π * ((1 - m - q : ℤ) : ℝ) := by
        push_cast; linear_combination -hu - (1/2) * hq
      exact mul_left_cancel₀ hπ.ne' this
    have h2 : |i.sg α * i.wid α| = i.wid α := by
      rw [abs_mul, i.sg_abs, one_mul, abs_of_pos hi.wid_pos]
    rw [h1, ← Int.cast_abs] at h2
    have h3 := hi.wid_pos
    have h4 := hi.wid_lt
    rw [← h2] at h3 h4
    have h5 : 0 < |1 - m - q| := by exact_mod_cast h3
    have h6 : |1 - m - q| < 1 := by exact_mod_cast h4
    omega
  · obtain ⟨q, hq⟩ := hi.rep k h2.le
    have h3 := hi.inside k h1 h2
    have h4 : |-(i.sg α * i.lst α k)| = |i.lst α k| := by rw [abs_neg, abs_mul, i.sg_abs, one_mul]
    rw [hθ, show -(π * (1 - i.sg α * i.wid α)) + 2 * π * n + 2 * k * (π * α) =
      π * (-(i.sg α * i.lst α k)) + 2 * π * ((n + q : ℤ) : ℝ) by rw [hq]; push_cast; ring,
      dpi_eq (by rw [h4]; linarith [hi.wid_pos]), h4]
    exact mul_lt_mul_of_pos_left (by linarith) hπ

/-- **Lemma 4.4**, first assertion.  The arcs between distinct tied edges are exactly the arcs of the
recorded triples: the first triples of all rows and, for a finite table, the second triple of the
last row. -/
theorem tied_arcs (hL : IsLen α N) (θ : ℝ) (m : ℕ) : TiedArc α θ m ↔
    ∃ i : Species, i.mem N ∧ m = i.len α ∧ ∃ n : ℤ, θ = -(π * (1 - i.sg α * i.wid α)) + 2 * π * n := by
  constructor
  · intro h
    obtain ⟨A, ς, hR, n, hθ⟩ := h.record
    -- the record is a triple of the table
    have key : ∃ i : Species, i.mem N ∧ m = i.len α ∧ A = i.wid α ∧ ς = i.sg α := by
      induction N using ENat.recTopCoe with
      | top =>
        have hi : Inf α := fun j h1 => hL.d_pos j h1 (ENat.natCast_lt_top j)
        have hm := hR.pos
        have hlt : ∀ j, m ≤ j → m < (row α j).u + (row α j).v := fun j hj => by
          have := D_ge hL.le_half j; omega
        obtain ⟨j, h1, hs⟩ := hi.exists_sw hL.pos hL.le_half m
        have hA : Adm α (j+1) := hi.adm hL.pos hL.le_half (by omega)
        rcases Rec.classify hA j (by omega) (by omega) m A ς hR (hlt j h1) with
          ⟨i, a, _, b, c, d⟩ | ⟨b, c, d⟩
        · exact ⟨.U i, ⟨a, le_top⟩, b, c, d⟩
        · refine ⟨.U (j+1), ⟨by omega, le_top⟩, ?_, ?_, ?_⟩
          · change m = (row α (j+1)).u
            rw [row_succ hL.le_half, Step.next_sw _ hs.2]; exact b
          · change A = (row α (j+1)).A
            rw [row_succ hL.le_half, Step.next_sw _ hs.2]; exact c
          · change ς = (row α (j+1)).σ
            rw [row_succ hL.le_half, Step.next_sw _ hs.2]; exact d
      | coe J =>
        have hC := hL.complete
        obtain ⟨hc, p, hp, _⟩ := hC.rational
        have hs : 0 < (row α J).u + (row α J).v := by have := v_pos α J; omega
        have hs' : (((row α J).u + (row α J).v : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
        have hsp : (((row α J).u + (row α J).v : ℕ) : ℝ) * α = p := by
          rw [mul_comm]; exact (eq_div_iff hs').1 hp
        have hpm : ∀ q : ℤ, ∃ n : ℤ, ς * (q:ℝ) = n := fun q => by
          rcases hR.sg with a | a <;> rw [a]
          · exact ⟨q, by ring⟩
          · exact ⟨-q, by push_cast; ring⟩
        have hlt : m < (row α J).u + (row α J).v := by
          rcases lt_trichotomy m ((row α J).u + (row α J).v) with h1 | h1 | h1
          · exact h1
          · exfalso
            obtain ⟨n1, hn1⟩ := hR.int
            obtain ⟨n2, hn2⟩ := hpm p
            have e : A = ((n1 - n2 : ℤ) : ℝ) := by
              push_cast; rw [← hn1, ← hn2, ← hsp, h1]; ring
            have a1 := hR.A_pos
            have a2 := hR.A_lt
            rw [e] at a1 a2
            have a3 : 0 < n1 - n2 := by exact_mod_cast a1
            have a4 : n1 - n2 < 1 := by exact_mod_cast a2
            omega
          · exfalso
            obtain ⟨n2, hn2⟩ := hpm p
            exact hR.lt _ hs h1 0 le_rfl hR.A_pos.le ⟨n2, by rw [← hn2, ← hsp]; ring⟩
        rcases Rec.classify hC.toAdm J hC.one_le le_rfl m A ς hR hlt with ⟨i, a, b, c⟩ | c
        · exact ⟨.U i, ⟨a, by exact_mod_cast b⟩, c⟩
        · exact ⟨.V J, ⟨hC.one_le, rfl⟩, c⟩
    obtain ⟨i, h1, h2, h3, h4⟩ := key
    exact ⟨i, h1, h2, n, by rw [hθ, h3, h4]⟩
  · rintro ⟨i, h1, rfl, n, rfl⟩
    exact (Species.data hL i (Species.idx_mem h1)).tiedArc n

/-- **Lemma 4.4**, second assertion.  At a row with A > c put t = π(1 - σA) and g = t + 2va.  Then
g ≡ π(1 - σ(A - 2c)) is strictly closer to π than t, and all edges in between are strictly
farther. -/
theorem first_closer (h : Adm α J) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) (hd : 0 < (row α j).d) :
    (∃ n : ℤ, tU α j + 2 * (row α j).v * (π * α) =
      π * (1 - (row α j).σ * ((row α j).A - 2 * (row α j).c)) + 2 * π * n) ∧
    dpi (tU α j) = π * (row α j).A ∧
    dpi (tU α j + 2 * (row α j).v * (π * α)) = π * |(row α j).A - 2 * (row α j).c| ∧
    |(row α j).A - 2 * (row α j).c| < (row α j).A ∧
    ∀ k : ℕ, 0 < k → k < (row α j).v →
      π * ((row α j).A + 2 * (row α j).c) ≤ dpi (tU α j + 2 * k * (π * α)) := by
  have hπ := Real.pi_pos
  have hI := h.inv j h2
  have hA := h.arc j h1 h2
  have hAc := hA.A_lt hI (u_pos α j h1)
  have hc := hI.c_pos
  have hd1 : (row α j).d = (row α j).A - (row α j).c := rfl
  have hs := sg_cases α j
  obtain ⟨_, ⟨m2, p2⟩⟩ := phase_int α j
  have e1 : tU α j + 2 * (row α j).v * (π * α) =
      π * (1 - (row α j).σ * ((row α j).A - 2 * (row α j).c)) + 2 * π * m2 := by
    unfold tU; rw [← p2]; ring
  refine ⟨⟨m2, e1⟩, dpi_tie (by linarith) (by linarith) hs, ?_, abs_lt.2 ⟨by linarith, by linarith⟩,
    fun k h3 h4 => ?_⟩
  · rw [e1, dpi_shift]
    rcases le_total 0 ((row α j).A - 2 * (row α j).c) with h3 | h3
    · rw [dpi_tie h3 (by linarith) hs, abs_of_nonneg h3]
    · have hs' : -(row α j).σ = 1 ∨ -(row α j).σ = -1 := by
        rcases hs with h4 | h4 <;> rw [h4] <;> norm_num
      have h4 := dpi_tie (A := -((row α j).A - 2 * (row α j).c)) (by linarith) (by linarith) hs'
      rw [neg_mul_neg] at h4
      rw [h4, abs_of_nonpos h3]
  · obtain ⟨n, hn⟩ := hA.Yrep k h4.le
    have h5 := abs_le.1 (hA.Yin k h3 h4)
    have h6 : |(row α j).σ * ((XY α j).2 k - (row α j).d)| ≤ 1 - (row α j).A - 2 * (row α j).c := by
      have h7 : |(row α j).σ| = 1 := by rcases hs with h3 | h3 <;> rw [h3] <;> simp
      rw [abs_mul, h7, one_mul, hd1]
      exact abs_le.2 ⟨by linarith [h5.1], by linarith [h5.2]⟩
    have e2 : tU α j + 2 * k * (π * α) =
        π * ((row α j).σ * ((XY α j).2 k - (row α j).d)) + 2 * π * ((n + 1 : ℤ) : ℝ) := by
      unfold tU; rw [hd1]; push_cast; linear_combination π * hn
    rw [e2, dpi_eq (h6.trans (by linarith))]
    exact mul_le_mul_of_nonneg_left (by linarith) hπ.le

/-- **Lemma 4.4**, last assertion.  In the last row A = c = 1/s and s = u + v, where α = p/s in
lowest terms, up ≡ -σ modulo s, and the two arcs are complementary: that of the first triple runs
from -t to t, the other from t to -t. -/
theorem last_pair (h : Complete α J) : (row α J).A = 1 / ((row α J).u + (row α J).v : ℕ) ∧
    (row α J).c = 1 / ((row α J).u + (row α J).v : ℕ) ∧
    (∃ p : ℤ, α = p / ((row α J).u + (row α J).v : ℕ) ∧
      IsCoprime p (((row α J).u + (row α J).v : ℕ) : ℤ) ∧
      ∃ m : ℤ, ((row α J).u : ℤ) * p = - (if (row α J).σ = 1 then 1 else -1) +
        m * ((row α J).u + (row α J).v : ℕ)) ∧
    π * (1 + (row α J).σ * (row α J).c) = -tU α J + 2 * π := by
  obtain ⟨h1, h2⟩ := h.rational
  have h3 : (row α J).A = (row α J).c := sub_eq_zero.1 h.d_last
  exact ⟨h3.trans h1, h1, h2, by unfold tU; rw [h3]; ring⟩

/-- Coincident end edges.  A segment of K ≥ 1 steps returning to its first edge, with all interior
edges strictly farther from π, exists only for rational α = p/s.  Then K = s, and the condition
is that the first edge lies at distance less than π/s from π. -/
theorem closed_arcs (h : Complete α J) (θ : ℝ) (K : ℕ) :
    (1 ≤ K ∧ (∃ n : ℤ, (K:ℝ) * α = n) ∧ ∀ k : ℕ, 0 < k → k < K → dpi θ < dpi (θ + 2 * k * (π * α))) ↔
      K = (row α J).u + (row α J).v ∧ dpi θ < π / ((row α J).u + (row α J).v : ℕ) := by
  have hπ := Real.pi_pos
  obtain ⟨hc, p, hp, hcop, _⟩ := h.rational
  obtain ⟨⟨m1, p1⟩, ⟨m2, p2⟩⟩ := phase_int α J
  have hA : (row α J).A = (row α J).c := sub_eq_zero.1 h.d_last
  have hu := u_pos α J h.one_le
  have hv := v_pos α J
  rw [hA] at p1
  set s := (row α J).u + (row α J).v with hs
  have hs0 : 0 < s := by omega
  have hsR : (0:ℝ) < s := by exact_mod_cast hs0
  have hsp : (s:ℝ) * α = p := by rw [hp]; field_simp
  constructor
  · rintro ⟨h1, ⟨n, hn⟩, h2⟩
    have hK : K = s := by
      have hdvd : (s:ℤ) ∣ K := by
        have h3 : (K:ℤ) * p = n * s := by
          have : (K:ℝ) * p = n * s := by rw [← hn, ← hsp]; ring
          exact_mod_cast this
        exact (IsCoprime.symm hcop).dvd_of_dvd_mul_right ⟨n, by rw [h3]; ring⟩
      have hle : s ≤ K := by exact_mod_cast Int.le_of_dvd (by exact_mod_cast h1) hdvd
      by_contra h3
      have h4 := h2 s hs0 (lt_of_le_of_ne hle (Ne.symm h3))
      rw [show θ + 2 * s * (π * α) = θ + 2 * π * ((p:ℤ):ℝ) by rw [← hsp]; ring, dpi_shift] at h4
      exact lt_irrefl _ h4
    refine ⟨hK, ?_⟩
    by_contra h3
    have h3 := not_lt.1 h3
    obtain ⟨n0, hn0⟩ := dpi_attained θ
    -- one of the interior edges is as close
    have key : ∀ k : ℕ, 0 < k → k < K → ∀ q : ℤ, ∀ ς : ℝ, (ς = 1 ∨ ς = -1) →
        (k:ℝ) * α = q - ς * (1 / s) → θ - π - 2 * π * n0 = ς * dpi θ → False := by
      intro k a b q ς hς hk h4
      refine absurd (h2 k a b) (not_lt.2 ((dpi_le _ (n0 + q)).trans ?_))
      rw [show θ + 2 * k * (π * α) - π - 2 * π * ((n0 + q : ℤ) : ℝ) = ς * (dpi θ - 2 * (π / s)) by
        push_cast; linear_combination h4 + 2 * π * hk]
      have h5 : |ς| = 1 := by rcases hς with rfl | rfl <;> norm_num
      have h6 : 0 < π / s := by positivity
      rw [abs_mul, h5, one_mul, abs_le]
      constructor <;> linarith
    have h5 : θ - π - 2 * π * n0 = dpi θ ∨ θ - π - 2 * π * n0 = -dpi θ := by
      rcases abs_choice (θ - π - 2 * π * n0) with h6 | h6
      · left; rw [hn0, h6]
      · right; rw [hn0, h6]; ring
    have hc' : (row α J).c = 1 / s := hc
    rcases sg_cases α J with hσ | hσ <;> rw [hσ, hc'] at p1 p2 <;> rcases h5 with h5 | h5
    · exact key (row α J).u (by omega) (by omega) m1 1 (Or.inl rfl) (by linarith) (by linarith)
    · exact key (row α J).v (by omega) (by omega) m2 (-1) (Or.inr rfl) (by linarith) (by linarith)
    · exact key (row α J).v (by omega) (by omega) m2 1 (Or.inl rfl) (by linarith) (by linarith)
    · exact key (row α J).u (by omega) (by omega) m1 (-1) (Or.inr rfl) (by linarith) (by linarith)
  · rintro ⟨rfl, h1⟩
    refine ⟨hs0, ⟨p, hsp⟩, fun k h2 h3 => ?_⟩
    obtain ⟨n0, hn0⟩ := dpi_attained θ
    obtain ⟨n1, hn1⟩ := dpi_attained (θ + 2 * k * (π * α))
    -- k p is not a multiple of s
    have h4 : (k:ℤ) * p - (n1 - n0) * s ≠ 0 := by
      intro h5
      have h6 : (s:ℤ) ∣ k := (IsCoprime.symm hcop).dvd_of_dvd_mul_right ⟨n1 - n0, by linarith⟩
      have h7 := Int.le_of_dvd (by exact_mod_cast h2) h6
      omega
    have h5 : (1:ℝ) ≤ |((k:ℤ) * p - (n1 - n0) * s : ℤ)| := by exact_mod_cast Int.one_le_abs h4
    have h6 : θ + 2 * k * (π * α) - π - 2 * π * n1 =
        (θ - π - 2 * π * n0) + 2 * (π / s) * (((k:ℤ) * p - (n1 - n0) * s : ℤ) : ℝ) := by
      push_cast; rw [← hsp]; field_simp; ring
    have h7 : 0 < π / s := by positivity
    have h8 : 2 * (π / s) ≤ |2 * (π / s) * (((k:ℤ) * p - (n1 - n0) * s : ℤ) : ℝ)| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (π / s))]
      exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast h5)
    have h9 := abs_sub_abs_le_abs_sub (2 * (π / s) * (((k:ℤ) * p - (n1 - n0) * s : ℤ) : ℝ))
      (-(θ - π - 2 * π * n0))
    rw [abs_neg, sub_neg_eq_add, add_comm _ (θ - π - 2 * π * n0), ← h6, ← hn1, ← hn0] at h9
    linarith

/-- For irrational α no segment returns to its first edge. -/
theorem no_closed_arc (hi : Irrational α) {K : ℕ} (hK : 1 ≤ K) (n : ℤ) : (K:ℝ) * α ≠ n := by
  intro h
  refine hi ⟨n / K, ?_⟩
  have : (K:ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  push_cast
  rw [div_eq_iff this, ← h]; ring

/-- The table of the paper for α = 3/7: residues (4,3), (3,1), (2,1), (1,1), lengths (1,1), (1,2),
(3,2), (5,2) and signs (+,-), (-,+), (-,+), (-,+). -/
theorem table_three_sevenths : row (3/7) 1 = ⟨1, 4/7, 1, 1, 3/7⟩ ∧ row (3/7) 2 = ⟨1, 3/7, -1, 2, 1/7⟩ ∧
    row (3/7) 3 = ⟨3, 2/7, -1, 2, 1/7⟩ ∧ row (3/7) 4 = ⟨5, 1/7, -1, 2, 1/7⟩ ∧ Complete (3/7) 4 := by
  have e1 : row (3/7) 1 = ⟨1, 4/7, 1, 1, 3/7⟩ := by
    change start (3/7) = _; unfold start; norm_num
  have e2 : row (3/7) 2 = ⟨1, 3/7, -1, 2, 1/7⟩ := by
    change (row (3/7) 1).next = _
    rw [e1, Step.next_sw _ (by unfold Step.d; norm_num)]; unfold Step.d; norm_num
  have e3 : row (3/7) 3 = ⟨3, 2/7, -1, 2, 1/7⟩ := by
    change (row (3/7) 2).next = _
    rw [e2, Step.next_not _ (by unfold Step.d; norm_num)]; unfold Step.d; norm_num
  have e4 : row (3/7) 4 = ⟨5, 1/7, -1, 2, 1/7⟩ := by
    change (row (3/7) 3).next = _
    rw [e3, Step.next_not _ (by unfold Step.d; norm_num)]; unfold Step.d; norm_num
  refine ⟨e1, e2, e3, e4, ⟨by norm_num, by norm_num, by norm_num, fun j h1 h2 => ?_⟩, ?_⟩
  · interval_cases j
    · rw [e1]; unfold Step.d; norm_num
    · rw [e2]; unfold Step.d; norm_num
    · rw [e3]; unfold Step.d; norm_num
  · rw [e4]; unfold Step.d; norm_num

#print axioms table_three_sevenths
#print axioms tied_arcs
#print axioms first_closer
#print axioms last_pair
#print axioms closed_arcs
#print axioms lattice
#print axioms residue_range
#print axioms Rec.classify
end XXZ.AnnalsGibbs.TBA.Plane
end
