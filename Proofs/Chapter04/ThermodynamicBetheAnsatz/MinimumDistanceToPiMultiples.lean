import AnnalsGibbs.ClaudeTBABker

/-!
Phases, vertices and edges of the arcs of the table in the easy plane: (4.15), (4.17), (4.18),
(4.19) and the positivity used for (3.8).  For D = u + v the end edges φ_D ± Da lie at distance
πd from π, all internal edges at distance at least π(d+2c), attained after u and v steps.
-/

noncomputable section
open Set
open scoped Real Classical

namespace XXZ.AnnalsGibbs.TBA.Plane

/-- t_u = π(1 - σA). -/
def tU (α : ℝ) (j : ℕ) : ℝ := π * (1 - (row α j).σ * (row α j).A)

/-- φ_u = t_u - ua, with a = πα. -/
def phU (α : ℝ) (j : ℕ) : ℝ := tU α j - (row α j).u * (π * α)

/-- φ_v = π(1 + σc) - va. -/
def phV (α : ℝ) (j : ℕ) : ℝ := π * (1 + (row α j).σ * (row α j).c) - (row α j).v * (π * α)

/-- φ_D = φ_u + φ_v - π. -/
def phD (α : ℝ) (j : ℕ) : ℝ := phU α j + phV α j - π

/-- θ_{j,k} = -t_u + (2k-1)a. -/
def thU (α : ℝ) (j k : ℕ) : ℝ := -tU α j + (2*k-1) * (π * α)

/-- The l-th edge φ_D + (D-2l)a of the arc of D = u+v. -/
def edgeD (α : ℝ) (j l : ℕ) : ℝ :=
  phD α j + (((row α j).u + (row α j).v : ℕ) - 2 * (l:ℝ)) * (π * α)

variable {α : ℝ} {J : ℕ}

/-- The phases are integral multiples of π. -/
theorem phases_int (α : ℝ) (j : ℕ) : (∃ m : ℤ, phU α j = π * m) ∧ (∃ m : ℤ, phV α j = π * m) ∧
    ∃ m : ℤ, phD α j = π * m := by
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := phase_int α j
  have h1 : phU α j = π * ((1 - m : ℤ) : ℝ) := by
    unfold phU tU; push_cast; rw [← hm]; ring
  have h2 : phV α j = π * ((1 - n : ℤ) : ℝ) := by
    unfold phV; push_cast; rw [← hn]; ring
  refine ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨1 - m - n, ?_⟩⟩
  unfold phD; rw [h1, h2]; push_cast; ring

/-- (4.19): -t_u + (2k-1)a ≡ φ_u + (2k-1-u)a modulo 2π. -/
theorem vertices (α : ℝ) (j k : ℕ) :
    ∃ m : ℤ, thU α j k = phU α j + (2*k-1-(row α j).u) * (π * α) + 2 * π * m := by
  obtain ⟨⟨m, hm⟩, _⟩ := phases_int α j
  refine ⟨-m, ?_⟩
  have h : tU α j = phU α j + (row α j).u * (π * α) := by unfold phU; ring
  unfold thU
  rw [h]
  push_cast
  linear_combination (-2) * hm

/-- (4.19) for every species, in particular for the two terminal ones: with t_i = π(1 - σ_i A_i)
the vertices are -t_i + (2k-1)a ≡ φ_i + (2k-1-u_i)a modulo 2π. -/
theorem Species.vertices (α : ℝ) (i : Species) (k : ℕ) :
    ∃ m : ℤ, -(π * (1 - i.sg α * i.wid α)) + (2*k-1) * (π * α) =
      i.phase α + (2*k-1-i.len α) * (π * α) + 2 * π * m := by
  obtain ⟨m, hm⟩ := i.phase_int (α := α)
  refine ⟨-m, ?_⟩
  have h : π * (1 - i.sg α * i.wid α) = i.phase α + i.len α * (π * α) := by
    unfold Species.phase; ring
  rw [h]
  push_cast
  linear_combination (-2) * hm

/-- The two length-one species have phases 0 and π. -/
theorem phases_one (α : ℝ) : phU α 1 = 0 ∧ phV α 1 = π := by
  constructor
  · change π * (1 - 1 * (1 - α)) - ((1:ℕ):ℝ) * (π * α) = 0; push_cast; ring
  · change π * (1 + 1 * α) - ((1:ℕ):ℝ) * (π * α) = π; push_cast; ring

/-- The first end edge is π(1 - σd). -/
theorem edge_zero (α : ℝ) (j : ℕ) : edgeD α j 0 = π * (1 - (row α j).σ * (row α j).d) := by
  unfold edgeD phD phU phV tU Step.d; push_cast; ring

/-- The edges of the arc of D in the coordinates used in `Arc`: edge_l = πy_l + 2πn with
y_0 = σ(1-d), y_D = -y_0 and |y_l| ≤ 1 - d - 2c inside, with the values -σ(1-d-2c) after u steps
and σ(1-d-2c) after v steps. -/
theorem edge_coord (h : Adm α J) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) :
    ∃ y : ℕ → ℝ, (∀ l, l ≤ (row α j).u + (row α j).v → ∃ n : ℤ, edgeD α j l = π * y l + 2 * π * n) ∧
      y 0 = (row α j).σ * (1 - (row α j).d) ∧
      y ((row α j).u + (row α j).v) = -((row α j).σ * (1 - (row α j).d)) ∧
      (∀ l, 0 < l → l < (row α j).u + (row α j).v → |y l| ≤ 1 - (row α j).d - 2 * (row α j).c) ∧
      y (row α j).u = -((row α j).σ * (1 - (row α j).d - 2 * (row α j).c)) ∧
      y (row α j).v = (row α j).σ * (1 - (row α j).d - 2 * (row α j).c) := by
  have hA := h.arc j h1 h2
  have hI := h.inv j h2
  have hu : 1 ≤ (row α j).u := u_pos α j h1
  have hs := sg_cases α j
  obtain ⟨p1, p2⟩ := phase_int α j
  obtain ⟨g1, g2, g3, g4⟩ := hA.glue_spec hI hu hs p1 p2
  set X := (XY α j).1
  set Y := (XY α j).2
  have hd1 : (row α j).d + 2 * (row α j).c ≤ 1 := by
    have := hA.A_lt hI hu; unfold Step.d; linarith
  have hσ : |(row α j).σ| = 1 := by rcases hs with h3 | h3 <;> rw [h3] <;> simp
  have hc := hI.c_pos
  have hd0 := hI.d_nonneg
  have hgu : glue (row α j) X Y (row α j).u = -(1 - (row α j).d - 2 * (row α j).c) := by
    rw [glue_left le_rfl, hA.Xu]; unfold Step.d; ring
  -- the reflected edge
  have hsym : glue (row α j) X Y (row α j).v = 1 - (row α j).d - 2 * (row α j).c := by
    obtain ⟨n1, e1⟩ := g4 (row α j).v (by omega)
    obtain ⟨n2, e2⟩ := g4 (row α j).u (by omega)
    obtain ⟨m1, q1⟩ := p1
    obtain ⟨m2, q2⟩ := p2
    have hv := g3 (row α j).v (by have := hI.v_pos; omega) (by omega)
    have hu' := g3 (row α j).u hu (by have := hI.v_pos; omega)
    -- the sum of the two is an even integer of modulus less than 2
    have e3 : (row α j).σ * (glue (row α j) X Y (row α j).v + glue (row α j) X Y (row α j).u) =
        2 * ((1 - m1 - m2 + n1 + n2 : ℤ) : ℝ) := by
      push_cast
      rw [mul_add, e1, e2, ← q1, ← q2]; unfold Step.d; ring
    have e4 : |(row α j).σ * (glue (row α j) X Y (row α j).v + glue (row α j) X Y (row α j).u)| < 2 := by
      rw [abs_mul, hσ, one_mul]
      exact (abs_add_le _ _).trans_lt (by linarith)
    have e5 := even_small e3 e4
    have e6 : (row α j).σ ≠ 0 := by rcases hs with h3 | h3 <;> rw [h3] <;> norm_num
    have e7 := (mul_eq_zero.1 e5).resolve_left e6
    rw [hgu] at e7
    linarith
  refine ⟨fun l => (row α j).σ * glue (row α j) X Y l, fun l hl => ?_, ?_, ?_, fun l h3 h4 => ?_, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := g4 l hl
    refine ⟨-n, ?_⟩
    have e0 := edge_zero α j
    have e1 : edgeD α j l = edgeD α j 0 - 2 * l * (π * α) := by unfold edgeD; push_cast; ring
    change _ = π * ((row α j).σ * glue (row α j) X Y l) + _
    rw [e1, e0, hn]; push_cast; ring
  · change (row α j).σ * glue (row α j) X Y 0 = _
    rw [g1]
  · change (row α j).σ * glue (row α j) X Y _ = _
    rw [g2, mul_neg]
  · change |(row α j).σ * glue (row α j) X Y l| ≤ _
    rw [abs_mul, hσ, one_mul]; exact g3 l h3 h4
  · change (row α j).σ * glue (row α j) X Y _ = _
    rw [hgu, mul_neg]
  · change (row α j).σ * glue (row α j) X Y _ = _
    rw [hsym]

/-- The signed offsets from π modulo 2π: -σπd and σπd at the two ends of the arc of D, and
σπ(d+2c), -σπ(d+2c) after u and after v steps. -/
theorem edge_signed (h : Adm α J) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) :
    edgeD α j 0 = π - (row α j).σ * π * (row α j).d ∧
    (∃ n : ℤ, edgeD α j ((row α j).u + (row α j).v) = π + (row α j).σ * π * (row α j).d + 2 * π * n) ∧
    (∃ n : ℤ, edgeD α j (row α j).u =
      π + (row α j).σ * π * ((row α j).d + 2 * (row α j).c) + 2 * π * n) ∧
    ∃ n : ℤ, edgeD α j (row α j).v =
      π - (row α j).σ * π * ((row α j).d + 2 * (row α j).c) + 2 * π * n := by
  obtain ⟨y, a1, a2, a3, a4, a5, a6⟩ := edge_coord h h1 h2
  refine ⟨by rw [edge_zero]; ring, ?_, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := a1 _ le_rfl
    rw [hn, a3]
    rcases sg_cases α j with hs | hs <;> rw [hs]
    · exact ⟨n-1, by push_cast; ring⟩
    · exact ⟨n, by ring⟩
  · obtain ⟨n, hn⟩ := a1 (row α j).u (by omega)
    rw [hn, a5]
    rcases sg_cases α j with hs | hs <;> rw [hs]
    · exact ⟨n-1, by push_cast; ring⟩
    · exact ⟨n, by ring⟩
  · obtain ⟨n, hn⟩ := a1 (row α j).v (by omega)
    rw [hn, a6]
    rcases sg_cases α j with hs | hs <;> rw [hs]
    · exact ⟨n, by ring⟩
    · exact ⟨n-1, by push_cast; ring⟩

/-- The absolute values of the coordinates. -/
theorem edge_abs (h : Adm α J) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) :
    ∃ y : ℕ → ℝ, (∀ l, l ≤ (row α j).u + (row α j).v → ∃ n : ℤ, edgeD α j l = π * y l + 2 * π * n) ∧
      |y 0| = 1 - (row α j).d ∧ |y ((row α j).u + (row α j).v)| = 1 - (row α j).d ∧
      (∀ l, 0 < l → l < (row α j).u + (row α j).v → |y l| ≤ 1 - (row α j).d - 2 * (row α j).c) ∧
      |y (row α j).u| = 1 - (row α j).d - 2 * (row α j).c ∧
      |y (row α j).v| = 1 - (row α j).d - 2 * (row α j).c := by
  obtain ⟨y, a1, a2, a3, a4, a5, a6⟩ := edge_coord h h1 h2
  have hI := h.inv j h2
  have hd1 : (row α j).d + 2 * (row α j).c ≤ 1 := by
    have := (h.arc j h1 h2).A_lt hI (u_pos α j h1); unfold Step.d; linarith
  have hσ : |(row α j).σ| = 1 := by rcases sg_cases α j with h3 | h3 <;> rw [h3] <;> simp
  have hc := hI.c_pos
  refine ⟨y, a1, ?_, ?_, a4, ?_, ?_⟩
  · rw [a2, abs_mul, hσ, one_mul, abs_of_nonneg (by linarith)]
  · rw [a3, abs_neg, abs_mul, hσ, one_mul, abs_of_nonneg (by linarith)]
  · rw [a5, abs_neg, abs_mul, hσ, one_mul, abs_of_nonneg (by linarith)]
  · rw [a6, abs_mul, hσ, one_mul, abs_of_nonneg (by linarith)]

/-- The distance of an angle from π modulo 2π. -/
def dpi (x : ℝ) : ℝ := ⨅ n : ℤ, |x - π - 2 * π * n|

theorem dpi_eq {y : ℝ} (hy : |y| ≤ 1) (n : ℤ) : dpi (π * y + 2 * π * n) = π * (1 - |y|) := by
  have hπ := Real.pi_pos
  have hb : BddBelow (range fun m : ℤ => |π * y + 2 * π * n - π - 2 * π * m|) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; exact abs_nonneg _⟩
  refine le_antisymm ?_ (le_ciInf fun m => ?_)
  · rcases le_total 0 y with h | h
    · refine (ciInf_le hb n).trans (le_of_eq ?_)
      rw [show π * y + 2 * π * n - π - 2 * π * n = -(π * (1 - y)) by ring, abs_neg, abs_of_nonneg
        (mul_nonneg hπ.le (by linarith [(abs_le.1 hy).2])), abs_of_nonneg h]
    · refine (ciInf_le hb (n-1)).trans (le_of_eq ?_)
      rw [show π * y + 2 * π * n - π - 2 * π * ((n - 1 : ℤ) : ℝ) = π * (1 + y) by push_cast; ring,
        abs_of_nonneg (mul_nonneg hπ.le (by linarith [(abs_le.1 hy).1])), abs_of_nonpos h]
      ring
  · have e : π * y + 2 * π * n - π - 2 * π * m = π * (y - (2 * ((m - n : ℤ) : ℝ) + 1)) := by
      push_cast; ring
    rw [e, abs_mul, abs_of_pos hπ]
    refine mul_le_mul_of_nonneg_left ?_ hπ.le
    have h1 : (1:ℝ) ≤ |2 * ((m - n : ℤ) : ℝ) + 1| := by
      have : (1:ℤ) ≤ |2 * (m - n) + 1| := Int.one_le_abs (by omega)
      exact_mod_cast this
    have h2 := abs_sub_abs_le_abs_sub (2 * ((m - n : ℤ) : ℝ) + 1) y
    rw [abs_sub_comm] at h2
    linarith

/-- The end edges of the arc of D_j are at distance πd_j from π, all internal edges at least
π(d_j+2c_j) away, with equality after u_j and after v_j steps. -/
theorem edge_dist (h : Adm α J) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) :
    dpi (edgeD α j 0) = π * (row α j).d ∧
    dpi (edgeD α j ((row α j).u + (row α j).v)) = π * (row α j).d ∧
    (∀ l, 0 < l → l < (row α j).u + (row α j).v →
      π * ((row α j).d + 2 * (row α j).c) ≤ dpi (edgeD α j l)) ∧
    dpi (edgeD α j (row α j).u) = π * ((row α j).d + 2 * (row α j).c) ∧
    dpi (edgeD α j (row α j).v) = π * ((row α j).d + 2 * (row α j).c) := by
  obtain ⟨y, a1, a2, a3, a4, a5, a6⟩ := edge_abs h h1 h2
  have hI := h.inv j h2
  have hc := hI.c_pos
  have hd := hI.d_nonneg
  have hπ := Real.pi_pos
  refine ⟨?_, ?_, fun l h3 h4 => ?_, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := a1 0 (Nat.zero_le _)
    rw [hn, dpi_eq (by rw [a2]; linarith), a2]; ring
  · obtain ⟨n, hn⟩ := a1 _ le_rfl
    rw [hn, dpi_eq (by rw [a3]; linarith), a3]; ring
  · obtain ⟨n, hn⟩ := a1 l h4.le
    have := a4 l h3 h4
    rw [hn, dpi_eq (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) hπ.le
  · obtain ⟨n, hn⟩ := a1 (row α j).u (by omega)
    rw [hn, dpi_eq (by rw [a5]; linarith), a5]; ring
  · obtain ⟨n, hn⟩ := a1 (row α j).v (by omega)
    rw [hn, dpi_eq (by rw [a6]; linarith), a6]; ring

/-- (3.8) in the easy plane: 2 cos φ_D sin(ka) sin((D-k)a) = cos(φ_D+(D-2k)a) - cos(φ_D+Da) > 0
for 0 < k < D. -/
theorem cond_pos (h : Adm α J) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) {k : ℕ} (hk : 0 < k)
    (hk2 : k < (row α j).u + (row α j).v) :
    2 * Real.cos (phD α j) * Real.sin (k * (π * α)) *
        Real.sin ((((row α j).u + (row α j).v : ℕ) - (k:ℝ)) * (π * α)) =
      Real.cos (edgeD α j k) - Real.cos (edgeD α j 0) ∧
    0 < Real.cos (edgeD α j k) - Real.cos (edgeD α j 0) := by
  have hπ := Real.pi_pos
  constructor
  · obtain ⟨m, hm⟩ := (phases_int α j).2.2
    have hs : Real.sin (phD α j) = 0 := by rw [hm, mul_comm]; exact Real.sin_int_mul_pi m
    unfold edgeD
    rw [Real.cos_add, Real.cos_add (phD α j), hs]
    generalize (((row α j).u + (row α j).v : ℕ) : ℝ) = D
    have e1 : (D - 2 * (k:ℝ)) * (π * α) = (D - k) * (π * α) - k * (π * α) := by ring
    have e2 : (D - 2 * ((0:ℕ):ℝ)) * (π * α) = (D - k) * (π * α) + k * (π * α) := by push_cast; ring
    rw [e1, e2, Real.cos_sub, Real.cos_add ((D-k) * (π * α))]
    ring
  · obtain ⟨y, a1, a2, a3, a4, a5, a6⟩ := edge_abs h h1 h2
    have hI := h.inv j h2
    have hc := hI.c_pos
    have hd := hI.d_nonneg
    have cs : ∀ l, l ≤ (row α j).u + (row α j).v → Real.cos (edgeD α j l) = Real.cos (π * |y l|) := by
      intro l hl
      obtain ⟨n, hn⟩ := a1 l hl
      rw [hn, show π * y l + 2 * π * n = π * y l + n * (2 * π) by ring, Real.cos_add_int_mul_two_pi,
        ← Real.cos_abs, abs_mul, abs_of_pos hπ]
    rw [cs k hk2.le, cs 0 (Nat.zero_le _), a2, sub_pos]
    have h3 := a4 k hk hk2
    refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
    · exact mul_le_of_le_one_right hπ.le (by linarith)
    · exact mul_lt_mul_of_pos_left (by linarith) hπ

/-- (4.17): min_{0<l<D} dist(la, πℤ) = πc, attained at l = v, and 1 - (A-c) ≥ 2c. -/
theorem width (h : Adm α J) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) :
    (∀ l : ℕ, 0 < l → l < (row α j).u + (row α j).v → ∀ n : ℤ,
      π * (row α j).c ≤ |l * (π * α) - π * n|) ∧
    (∃ n : ℤ, |(row α j).v * (π * α) - π * n| = π * (row α j).c) ∧
    2 * (row α j).c ≤ 1 - ((row α j).A - (row α j).c) := by
  have hπ := Real.pi_pos
  have hI := h.inv j h2
  have hu : 1 ≤ (row α j).u := u_pos α j h1
  have hc := hI.c_pos
  have hd := hI.d_nonneg
  have hs := sg_cases α j
  have hσ : |(row α j).σ| = 1 := by rcases hs with h3 | h3 <;> rw [h3] <;> simp
  refine ⟨fun l h3 h4 n => ?_, ?_, by have := (h.arc j h1 h2).A_lt hI hu; linarith⟩
  · obtain ⟨y, a1, _, _, a4, _, _⟩ := edge_abs h h1 h2
    obtain ⟨m, hm⟩ := a1 l h4.le
    have e1 : edgeD α j l = edgeD α j 0 - 2 * l * (π * α) := by unfold edgeD; push_cast; ring
    rw [e1, edge_zero] at hm
    have e2 : y l = 1 - (row α j).σ * (row α j).d - 2 * l * α - 2 * m := by
      have : π * y l = π * (1 - (row α j).σ * (row α j).d - 2 * l * α - 2 * m) := by
        linear_combination -hm
      exact mul_left_cancel₀ hπ.ne' this
    have b := abs_le.1 (a4 l h3 h4)
    have e3 : l * (π * α) - π * n = π * (l * α - n) := by ring
    rw [e3, abs_mul, abs_of_pos hπ]
    refine mul_le_mul_of_nonneg_left ?_ hπ.le
    -- l α + m lies in [c, 1-c] up to the sign of σ d
    have b1 : (row α j).c ≤ l * α + m ∧ l * α + m ≤ 1 - (row α j).c := by
      rw [e2] at b
      rcases hs with h5 | h5 <;> rw [h5] at b <;> constructor <;> linarith [b.1, b.2]
    rcases le_or_gt (-m) n with h6 | h6
    · rcases h6.eq_or_lt with h7 | h7
      · have : (n:ℝ) = -m := by rw [← h7]; push_cast; ring
        rw [this, sub_neg_eq_add]; exact b1.1.trans (le_abs_self _)
      · have : (-m:ℝ) + 1 ≤ n := by exact_mod_cast h7
        rw [abs_sub_comm]
        exact le_trans (by linarith [b1.2]) (le_abs_self _)
    · have : (n:ℝ) + 1 ≤ -m := by exact_mod_cast h6
      exact le_trans (by linarith [b1.1]) (le_abs_self _)
  · obtain ⟨_, ⟨n, hn⟩⟩ := phase_int α j
    refine ⟨n, ?_⟩
    have : (row α j).v * (π * α) - π * n = π * ((row α j).σ * (row α j).c) := by rw [← hn]; ring
    rw [this, abs_mul, abs_of_pos hπ, abs_mul, hσ, one_mul, abs_of_pos hc]

#print axioms edge_dist
#print axioms cond_pos
#print axioms width
#print axioms vertices
#print axioms Species.vertices
#print axioms edge_signed
end XXZ.AnnalsGibbs.TBA.Plane
end
