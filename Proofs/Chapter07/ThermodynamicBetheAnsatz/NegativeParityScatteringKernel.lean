import AnnalsGibbs.ClaudeTBAKap

/-!
The species of an easy-plane table and the scattering kernels (7.2), (7.3).  The species U j is the
first triple of row j, and V j is the second triple of row j, used only in the terminal row, where
U J and V J are the species + and -.  The kernel B_ij, defined by (7.3), is written as a sum over
the vertices of the arc of i.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Classical

namespace XXZ.AnnalsGibbs.TBA.Plane
open Scat (w sum_w)

/-! ### The kernels (7.2) and (7.3) -/

/-- a(n, φ; x) for φ ∈ πℤ, in the form (7.4) with a = πα. -/
def aK (α : ℝ) (n : ℤ) (φ x : ℝ) : ℝ :=
  Real.sin (φ + n * (π*α)) / (2*π*(Real.cosh x - Real.cos (φ + n * (π*α))))

/-- B for strings of lengths n, n' and phases φ, φ', from (7.3). -/
def bK (α : ℝ) (n n' : ℕ) (φ φ' x : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (min n n' + 1), w (min n n') l * aK α (|(n:ℤ) - n'| + 2*l) (φ + φ') x

/-- (7.2) and (7.4) agree. -/
theorem aLog_eq_aK (α : ℝ) (n m : ℤ) (x : ℝ) :
    Scat.aLog (fun w => Complex.sinh (w / 2)) ((π * α : ℝ) * Complex.I) n (m * π) x =
      (aK α n (m * π) x : ℂ) := Scat.aLog_plane α n m x

/-- The kernel as K_y, where φ + nπα = π(1 - y) modulo 2π. -/
theorem aK_eq {α φ y : ℝ} {n m : ℤ} (h : φ + n * (π*α) = π * (1 - y) + 2*π*m) (x : ℝ) :
    aK α n φ x = KK y x := by
  unfold aK KK
  have h1 : φ + n * (π*α) = (π - π*y) + m * (2*π) := by rw [h]; ring
  rw [h1, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, Real.sin_pi_sub, Real.cos_pi_sub,
    sub_neg_eq_add]

/-- a(-n, φ) = -a(n, φ) for φ ∈ πℤ. -/
theorem aK_neg {α φ : ℝ} {m : ℤ} (h : φ = m * π) (n : ℤ) (x : ℝ) :
    aK α (-n) φ x = - aK α n φ x := by
  unfold aK
  have h1 : φ + ((-n : ℤ) : ℝ) * (π*α) = -(φ + n * (π*α)) + m * (2*π) := by
    rw [h]; push_cast; ring
  rw [h1, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, Real.sin_neg, Real.cos_neg, neg_div]

theorem bK_symm (α : ℝ) (n n' : ℕ) (φ φ' x : ℝ) : bK α n n' φ φ' x = bK α n' n φ' φ x := by
  unfold bK; rw [min_comm, abs_sub_comm, add_comm φ]

/-- The sum (7.3) over the full range 0 ≤ l ≤ n: the additional terms cancel. -/
theorem full_range {h : ℤ → ℝ} (hodd : ∀ q, h (-q) = - h q) {n n' : ℕ} (h1 : 1 ≤ n) (h2 : 1 ≤ n') :
    ∑ l ∈ Finset.range (min n n' + 1), w (min n n') l * h (|(n:ℤ) - n'| + 2*l) =
      trap (fun l => h ((n':ℤ) - n + 2*l)) n := by
  rw [sum_w (fun l => h (|(n:ℤ) - n'| + 2*l)) (le_min h1 h2)]
  rcases le_total n n' with h3 | h3
  · rw [min_eq_left h3]
    refine trap_congr fun l _ => ?_
    rw [abs_of_nonpos (by omega)]; congr 1; ring
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + n' := ⟨n - n', by omega⟩
    rw [min_eq_right h3, trap_split (fun l => h ((n':ℤ) - ((q + n' : ℕ) : ℤ) + 2*l)) q n']
    have e1 : trap (fun l => h ((n':ℤ) - ((q + n' : ℕ) : ℤ) + 2*l)) q = 0 := by
      refine trap_odd fun l hl => ?_
      rw [← hodd]; congr 1
      push_cast [Nat.cast_sub hl]; ring
    rw [e1, zero_add]
    refine trap_congr fun l _ => ?_
    rw [abs_of_nonneg (by push_cast; omega)]; congr 1; push_cast; ring

/-! ### The arcs along the table -/

/-- The vertex lists of the two triples of row j. -/
def XY (α : ℝ) : ℕ → (ℕ → ℝ) × (ℕ → ℝ)
  | 0 => (fun _ => 0, fun _ => 0)
  | 1 => (fun l => if l = 0 then α else -α, fun m => if m = 0 then 1 - α else -(1 - α))
  | n+2 => if (row α (n+1)).d < (row α (n+1)).c then
      ((XY α (n+1)).2, glue (row α (n+1)) (XY α (n+1)).1 (XY α (n+1)).2)
    else (glue (row α (n+1)) (XY α (n+1)).1 (XY α (n+1)).2, (XY α (n+1)).2)

theorem Adm.arc {α : ℝ} {J : ℕ} (h : Adm α J) : ∀ j, 1 ≤ j → j ≤ J →
    Arc α (row α j) (XY α j).1 (XY α j).2
  | 0 => fun h1 => absurd h1 (by norm_num)
  | 1 => fun _ _ => Arc.start
  | n+2 => fun _ h2 => by
    have ih := h.arc (n+1) (by omega) (by omega)
    have hp := phase_int α (n+1)
    have h3 := ih.next (h.inv (n+1) (by omega)) (u_pos α (n+1) (by omega)) (sg_cases α (n+1)) hp.1 hp.2
    have e1 : row α (n+2) = (row α (n+1)).next := rfl
    have e2 : XY α (n+2) = if (row α (n+1)).d < (row α (n+1)).c then
      ((XY α (n+1)).2, glue (row α (n+1)) (XY α (n+1)).1 (XY α (n+1)).2)
        else (glue (row α (n+1)) (XY α (n+1)).1 (XY α (n+1)).2, (XY α (n+1)).2) := rfl
    rw [e1, e2]
    by_cases hs : (row α (n+1)).d < (row α (n+1)).c
    · rw [ite_eq_left hs] at h3
      rw [ite_eq_left hs]; exact h3
    · rw [ite_eq_right hs] at h3
      rw [ite_eq_right hs]; exact h3

/-! ### Species -/

/-- U j is the first triple of row j, V j the second. -/
inductive Species
  | U (j : ℕ)
  | V (j : ℕ)

namespace Species

/-- The species of a table with N rows: U 1, …, U N, and V N if N is finite. -/
def mem (N : ℕ∞) : Species → Prop
  | U j => 1 ≤ j ∧ (j:ℕ∞) ≤ N
  | V j => 1 ≤ j ∧ (j:ℕ∞) = N

/-- The row of a species. -/
def idx : Species → ℕ
  | U j => j
  | V j => j

/-- The length u_i. -/
def len (α : ℝ) : Species → ℕ
  | U j => (row α j).u
  | V j => (row α j).v

/-- The width A_i. -/
def wid (α : ℝ) : Species → ℝ
  | U j => (row α j).A
  | V j => (row α j).c

/-- The sign σ_i. -/
def sg (α : ℝ) : Species → ℝ
  | U j => (row α j).σ
  | V j => -(row α j).σ

/-- The phase (4.15): φ_i = π(1 - σ_i A_i) - u_i a. -/
def phase (α : ℝ) (i : Species) : ℝ := π * (1 - i.sg α * i.wid α) - i.len α * (π*α)

/-- The vertices of the arc. -/
def lst (α : ℝ) : Species → ℕ → ℝ
  | U j => (XY α j).1
  | V j => (XY α j).2

/-- a_i = a(u_i, φ_i; ·). -/
def a (α : ℝ) (i : Species) (x : ℝ) : ℝ := aK α (i.len α) (i.phase α) x

/-- B_ij of (7.3). -/
def B (α : ℝ) (i j : Species) (x : ℝ) : ℝ := bK α (i.len α) (j.len α) (i.phase α) (j.phase α) x

theorem B_symm (α : ℝ) (i j : Species) (x : ℝ) : B α i j x = B α j i x := bK_symm _ _ _ _ _ _

variable {α : ℝ}

theorem sg_cases (i : Species) : i.sg α = 1 ∨ i.sg α = -1 := by
  cases i with
  | U j => exact Plane.sg_cases α j
  | V j => rcases Plane.sg_cases α j with h | h <;> simp [sg, h]

theorem sg_sq (i : Species) : i.sg α * i.sg α = 1 := by
  rcases i.sg_cases (α := α) with h | h <;> rw [h] <;> norm_num

theorem sg_abs (i : Species) : |i.sg α| = 1 := by
  rcases i.sg_cases (α := α) with h | h <;> rw [h] <;> norm_num

theorem phase_int (i : Species) : ∃ m : ℤ, i.phase α = m * π := by
  cases i with
  | U j =>
    obtain ⟨m, hm⟩ := (Plane.phase_int α j).1
    refine ⟨1 - m, ?_⟩
    simp only [phase, sg, wid, len]
    push_cast; rw [← hm]; ring
  | V j =>
    obtain ⟨m, hm⟩ := (Plane.phase_int α j).2
    refine ⟨1 - m, ?_⟩
    simp only [phase, sg, wid, len]
    push_cast; rw [← hm]; ring

/-- The arc data of one species. -/
structure Data (α : ℝ) (i : Species) : Prop where
  len_pos : 1 ≤ i.len α
  wid_pos : 0 < i.wid α
  wid_lt : i.wid α < 1
  zero : i.lst α 0 = 1 - i.wid α
  last : i.lst α (i.len α) = -(1 - i.wid α)
  sym : ∀ l, l ≤ i.len α → i.lst α (i.len α - l) = - i.lst α l
  inside : ∀ l, 0 < l → l < i.len α → |i.lst α l| < 1 - i.wid α
  rep : ∀ l : ℕ, l ≤ i.len α → ∃ m : ℤ,
    i.sg α * i.lst α l = 1 - i.sg α * i.wid α - 2*l*α + 2*m

variable {N : ℕ∞}

theorem data (hL : IsLen α N) (i : Species) (hi : 1 ≤ i.idx ∧ (i.idx:ℕ∞) ≤ N) : Data α i := by
  cases i with
  | U j =>
    have h1 : 1 ≤ j := hi.1
    have h2 : (j:ℕ∞) ≤ N := hi.2
    have hA := hL.adm h1 h2
    have hI := hA.inv j le_rfl
    have hu := u_pos α j h1
    have h := hA.arc j h1 le_rfl
    have hp := Plane.phase_int α j
    have h3 := h.A_lt hI hu
    have h4 := hI.c_pos
    have h5 := hI.c_le
    refine ⟨hu, h4.trans_le h5, by simp only [wid]; linarith, h.X0, h.Xu,
      fun l hl => h.X_sym hI hu (Plane.sg_cases α j) hp.1 hl, fun l a b => ?_, h.Xrep⟩
    exact (h.Xin l a b).trans_lt (by simp only [wid]; linarith)
  | V j =>
    have h1 : 1 ≤ j := hi.1
    have h2 : (j:ℕ∞) ≤ N := hi.2
    have hA := hL.adm h1 h2
    have hI := hA.inv j le_rfl
    have hu := u_pos α j h1
    have h := hA.arc j h1 le_rfl
    have hp := Plane.phase_int α j
    have h3 := h.A_lt hI hu
    have h4 := hI.c_pos
    have h5 := hI.c_le
    refine ⟨hI.v_pos, h4, by simp only [wid]; linarith, h.Y0, h.Yv,
      fun l hl => h.Y_sym hI hu (Plane.sg_cases α j) hp.2 hl, fun l a b => ?_, fun l hl => ?_⟩
    · exact (h.Yin l a b).trans_lt (by simp only [wid]; linarith)
    · obtain ⟨m, hm⟩ := h.Yrep l hl
      exact ⟨m, by simp only [sg, wid, lst]; rw [hm]; ring⟩

theorem idx_mem {i : Species} (hi : i.mem N) : 1 ≤ i.idx ∧ (i.idx:ℕ∞) ≤ N := by
  cases i with
  | U j => exact hi
  | V j => exact ⟨hi.1, hi.2.le⟩

/-- a_i = σ_i K_{A_i}. -/
theorem a_eq (i : Species) (x : ℝ) : i.a α x = i.sg α * KK (i.wid α) x := by
  unfold a
  rw [aK_eq (y := i.sg α * i.wid α) (m := 0) (by unfold phase; push_cast; ring)]
  rcases i.sg_cases (α := α) with h | h <;> rw [h]
  · rw [one_mul, one_mul]
  · rw [neg_one_mul, neg_one_mul, KK_odd]

/-- B_ij is σ_j times a sum over the vertices of the arc of i. -/
theorem B_eq {i j : Species} (hi : Data α i) (hj : 1 ≤ j.len α) (x : ℝ) :
    B α i j x = j.sg α * trap (fun l => KK (j.wid α - i.lst α l) x) (i.len α) := by
  obtain ⟨m1, p1⟩ := i.phase_int (α := α)
  obtain ⟨m2, p2⟩ := j.phase_int (α := α)
  unfold B bK
  rw [full_range (h := fun q => aK α q (i.phase α + j.phase α) x)
    (fun q => aK_neg (m := m1 + m2) (by rw [p1, p2]; push_cast; ring) q x) hi.len_pos hj]
  -- the vertex l corresponds to the vertex n - l of the arc
  have e1 : ∀ l, l ≤ i.len α → aK α ((j.len α : ℤ) - i.len α + 2*l) (i.phase α + j.phase α) x =
      KK (j.sg α * j.wid α - i.sg α * i.lst α (i.len α - l)) x := by
    intro l hl
    obtain ⟨m, hm⟩ := hi.rep (i.len α - l) (Nat.sub_le _ _)
    rw [Nat.cast_sub hl] at hm
    refine aK_eq (m := -m) ?_ x
    rw [hm]
    unfold phase
    push_cast; ring
  rw [trap_congr e1, trap_reflect (fun l => KK (j.sg α * j.wid α - i.sg α * i.lst α l) x)]
  -- both signs can be taken out
  have e2 : ∀ y : ℝ, trap (fun l => KK (y - i.sg α * i.lst α l) x) (i.len α) =
      trap (fun l => KK (y - i.lst α l) x) (i.len α) := by
    intro y
    rcases i.sg_cases (α := α) with h | h
    · simp only [h, one_mul]
    · rw [← trap_reflect (fun l => KK (y - i.lst α l) x)]
      exact trap_congr fun l hl => by rw [hi.sym l hl, h, neg_one_mul]
  rw [e2]
  rcases j.sg_cases (α := α) with h | h
  · rw [h, one_mul]; simp only [one_mul]
  · rw [h, ← trap_mul, ← trap_reflect (fun l => -1 * KK (j.wid α - i.lst α l) x)]
    exact trap_congr fun l hl => by
      rw [hi.sym l hl, neg_one_mul, neg_one_mul, ← KK_odd]; congr 1; ring

/-- (7.12): in the terminal row a_- = -a_+ and B_{i,-} = -B_{i,+} for every species i. -/
theorem a_minus {J : ℕ} (hd : (row α J).d = 0) (x : ℝ) : (V J).a α x = - (U J).a α x := by
  rw [a_eq, a_eq]
  have : (row α J).c = (row α J).A := by unfold Step.d at hd; linarith
  simp only [sg, wid, this]; ring

theorem B_minus {J : ℕ} (hd : (row α J).d = 0) {i : Species} (hi : Data α i)
    (hU : 1 ≤ (U J).len α) (x : ℝ) : B α i (V J) x = - B α i (U J) x := by
  rw [B_eq (j := V J) hi (Plane.v_pos α J), B_eq (j := U J) hi hU]
  have : (row α J).c = (row α J).A := by unfold Step.d at hd; linarith
  simp only [sg, wid, this]; ring

theorem B_minus' {J : ℕ} (hd : (row α J).d = 0) {i : Species} (hi : Data α i)
    (hU : 1 ≤ (U J).len α) (x : ℝ) : B α (V J) i x = - B α (U J) i x := by
  rw [B_symm, B_minus hd hi hU, B_symm]

end Species

#print axioms full_range
#print axioms Species.data
#print axioms Species.B_eq
#print axioms Species.B_minus
end XXZ.AnnalsGibbs.TBA.Plane
end
