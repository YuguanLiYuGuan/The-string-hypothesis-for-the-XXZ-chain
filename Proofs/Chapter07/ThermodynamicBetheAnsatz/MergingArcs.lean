import AnnalsGibbs.ClaudeTBAKKer

/-!
The arcs of the rows (Lemma 4.4, in the form needed for the scattering kernels).  The vertices of
the arc of U = (u, A, σ), measured from π in units of π and up to the sign σ, are X_0, …, X_u with
X_0 = 1 - A, X_u = -(1 - A) and |X_l| ≤ 1 - A - 2c inside; similarly Y_0, …, Y_v for V = (v, c, -σ).
The lists are propagated through the table: the arc of D = u + v is the arc of U shifted by c,
followed by the reflected arc of V shifted by A.  G_U = Σ over edges of cosh(πk X_l) satisfies
G_D = C_c G_u + C_A G_v - 2 sinh(πk) sinh(πkd) and S_c G_u + S_A G_v = 2 C_d.
-/

noncomputable section
open Finset
open scoped Real Classical

namespace XXZ.AnnalsGibbs.TBA.Plane

/-- Sum over the edges of a list: weight one at the two ends, two inside. -/
def trap (h : ℕ → ℝ) (m : ℕ) : ℝ := ∑ l ∈ range m, (h l + h (l+1))

theorem trap_congr {h h' : ℕ → ℝ} {m : ℕ} (e : ∀ l, l ≤ m → h l = h' l) : trap h m = trap h' m := by
  refine Finset.sum_congr rfl fun l hl => ?_
  have := Finset.mem_range.1 hl
  rw [e l (by omega), e (l+1) (by omega)]

theorem trap_reflect (h : ℕ → ℝ) (m : ℕ) : trap (fun l => h (m - l)) m = trap h m := by
  unfold trap
  rw [← Finset.sum_range_reflect (fun l => h l + h (l+1)) m]
  refine Finset.sum_congr rfl fun l hl => ?_
  have := Finset.mem_range.1 hl
  change h (m - l) + h (m - (l+1)) = _
  rw [show m - (l+1) = m - 1 - l by omega, show m - l = m - 1 - l + 1 by omega, add_comm]

theorem trap_add (h h' : ℕ → ℝ) (m : ℕ) : trap (fun l => h l + h' l) m = trap h m + trap h' m := by
  unfold trap; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ => by ring

theorem trap_mul (c : ℝ) (h : ℕ → ℝ) (m : ℕ) : trap (fun l => c * h l) m = c * trap h m := by
  unfold trap; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring

/-- An odd list has vanishing sum. -/
theorem trap_odd {h : ℕ → ℝ} {m : ℕ} (e : ∀ l, l ≤ m → h (m - l) = - h l) : trap h m = 0 := by
  have h1 := trap_reflect h m
  have h2 : trap (fun l => h (m - l)) m = trap (fun l => (-1) * h l) m :=
    trap_congr fun l hl => by rw [e l hl]; ring
  rw [h2, trap_mul] at h1
  linarith

theorem trap_split (h : ℕ → ℝ) (m n : ℕ) :
    trap h (m+n) = trap h m + trap (fun l => h (m+l)) n := by
  unfold trap; rw [Finset.sum_range_add]; rfl

/-- Changing the last vertex of a list. -/
theorem trap_last {h h' : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m) (e : ∀ l, l < m → h l = h' l) :
    trap h m = trap h' m + (h m - h' m) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  unfold trap
  rw [Finset.sum_range_succ, Finset.sum_range_succ, e n (Nat.lt_succ_self n)]
  have : ∑ l ∈ range n, (h l + h (l+1)) = ∑ l ∈ range n, (h' l + h' (l+1)) :=
    Finset.sum_congr rfl fun l hl => by
      have := Finset.mem_range.1 hl
      rw [e l (by omega), e (l+1) (by omega)]
  rw [this]; ring

/-- The vertices of the two arcs of a stage. -/
structure Arc (α : ℝ) (r : Step) (X Y : ℕ → ℝ) : Prop where
  X0 : X 0 = 1 - r.A
  Xu : X r.u = -(1 - r.A)
  Xin : ∀ l, 0 < l → l < r.u → |X l| ≤ 1 - r.A - 2*r.c
  Xrep : ∀ l : ℕ, l ≤ r.u → ∃ n : ℤ, r.σ * X l = 1 - r.σ * r.A - 2*l*α + 2*n
  Y0 : Y 0 = 1 - r.c
  Yv : Y r.v = -(1 - r.c)
  Yin : ∀ m, 0 < m → m < r.v → |Y m| ≤ 1 - r.c - 2*r.A
  Yrep : ∀ m : ℕ, m ≤ r.v → ∃ n : ℤ, -r.σ * Y m = 1 + r.σ * r.c - 2*m*α + 2*n

/-- The arc of D = u + v. -/
def glue (r : Step) (X Y : ℕ → ℝ) (l : ℕ) : ℝ :=
  if l ≤ r.u then X l + r.c else if l < r.u + r.v then r.A - Y (l - r.u) else -(1 - r.d)

theorem glue_left {r : Step} {X Y : ℕ → ℝ} {l : ℕ} (h : l ≤ r.u) : glue r X Y l = X l + r.c :=
  ite_eq_left h

theorem glue_right {r : Step} {X Y : ℕ → ℝ} {m : ℕ} (h1 : 0 < m) (h2 : m < r.v) :
    glue r X Y (r.u + m) = r.A - Y m := by
  have a1 : ¬ (r.u + m ≤ r.u) := by omega
  have a2 : r.u + m < r.u + r.v := by omega
  unfold glue
  rw [ite_eq_right a1, ite_eq_left a2, Nat.add_sub_cancel_left]

theorem glue_last {r : Step} {X Y : ℕ → ℝ} (hv : 1 ≤ r.v) :
    glue r X Y (r.u + r.v) = -(1 - r.d) := by
  have a1 : ¬ (r.u + r.v ≤ r.u) := by omega
  unfold glue
  rw [ite_eq_right a1, ite_eq_right (lt_irrefl _)]

theorem Arc.start {α : ℝ} : Arc α (start α) (fun l => if l = 0 then α else -α)
    (fun m => if m = 0 then 1 - α else -(1 - α)) where
  X0 := by simp [Plane.start]
  Xu := by simp [Plane.start]
  Xin l h1 h2 := by simp only [Plane.start] at h2; omega
  Xrep l hl := by
    simp only [Plane.start] at hl ⊢
    refine ⟨0, ?_⟩
    rcases Nat.eq_zero_or_pos l with rfl | h
    · simp
    · obtain rfl : l = 1 := by omega
      simp; ring
  Y0 := by simp [Plane.start]
  Yv := by simp [Plane.start]
  Yin m h1 h2 := by simp only [Plane.start] at h2; omega
  Yrep m hm := by
    simp only [Plane.start] at hm ⊢
    rcases Nat.eq_zero_or_pos m with rfl | h
    · exact ⟨-1, by simp; ring⟩
    · obtain rfl : m = 1 := by omega
      exact ⟨0, by simp; ring⟩

/-- The arc of D with the arc of V kept: one step of the table without ordering. -/
theorem Arc.glue_spec {α : ℝ} {r : Step} {X Y : ℕ → ℝ} (h : Arc α r X Y) (hI : r.Inv)
    (hu : 1 ≤ r.u) (hs : r.σ = 1 ∨ r.σ = -1)
    (p1 : ∃ m : ℤ, r.σ * r.A + r.u * α = m) (p2 : ∃ m : ℤ, -r.σ * r.c + r.v * α = m) :
    glue r X Y 0 = 1 - r.d ∧ glue r X Y (r.u + r.v) = -(1 - r.d) ∧
    (∀ l, 0 < l → l < r.u + r.v → |glue r X Y l| ≤ 1 - r.d - 2*r.c) ∧
    ∀ l : ℕ, l ≤ r.u + r.v → ∃ n : ℤ, r.σ * glue r X Y l = 1 - r.σ * r.d - 2*l*α + 2*n := by
  have hv := hI.v_pos
  have hc := hI.c_pos
  have hcA := hI.c_le
  have hA1 : r.A + r.c ≤ 1 := by
    have h3 := hI.det
    have h4 : (1:ℝ) ≤ r.u := by exact_mod_cast hu
    have h5 : (1:ℝ) ≤ r.v := by exact_mod_cast hv
    nlinarith
  have hd : r.d = r.A - r.c := rfl
  refine ⟨?_, ?_, fun l h1 h2 => ?_, fun l hl => ?_⟩
  · unfold glue; rw [ite_eq_left (Nat.zero_le _), h.X0, hd]; ring
  · unfold glue; rw [ite_eq_right (by omega), ite_eq_right (lt_irrefl _)]
  · unfold glue
    by_cases h3 : l ≤ r.u
    · rw [ite_eq_left h3]
      rcases h3.eq_or_lt with rfl | h3
      · rw [h.Xu, hd, abs_le]; constructor <;> linarith
      · have := abs_le.1 (h.Xin l h1 h3)
        rw [hd, abs_le]; constructor <;> linarith [this.1, this.2]
    · rw [ite_eq_right h3, ite_eq_left h2]
      have := abs_le.1 (h.Yin (l - r.u) (by omega) (by omega))
      rw [hd, abs_le]; constructor <;> linarith [this.1, this.2]
  · obtain ⟨m1, p1⟩ := p1
    obtain ⟨m2, p2⟩ := p2
    unfold glue
    by_cases h3 : l ≤ r.u
    · rw [ite_eq_left h3]
      obtain ⟨n, hn⟩ := h.Xrep l h3
      exact ⟨n, by rw [mul_add, hn, hd]; ring⟩
    · rw [ite_eq_right h3]
      by_cases h4 : l < r.u + r.v
      · rw [ite_eq_left h4]
        obtain ⟨n, hn⟩ := h.Yrep (l - r.u) (by omega)
        refine ⟨n + m1, ?_⟩
        have e : ((l - r.u : ℕ) : ℝ) = l - r.u := by rw [Nat.cast_sub (by omega)]
        rw [e] at hn
        push_cast
        rw [← p1, hd]
        linear_combination hn
      · rw [ite_eq_right h4]
        obtain rfl : l = r.u + r.v := by omega
        rcases hs with hs | hs
        · refine ⟨m1 + m2 - 1, ?_⟩
          push_cast
          rw [← p1, ← p2, hs, hd]; ring
        · refine ⟨m1 + m2, ?_⟩
          push_cast
          rw [← p1, ← p2, hs, hd]; ring

theorem Arc.next {α : ℝ} {r : Step} {X Y : ℕ → ℝ} (h : Arc α r X Y) (hI : r.Inv)
    (hu : 1 ≤ r.u) (hs : r.σ = 1 ∨ r.σ = -1)
    (p1 : ∃ m : ℤ, r.σ * r.A + r.u * α = m) (p2 : ∃ m : ℤ, -r.σ * r.c + r.v * α = m) :
    if r.d < r.c then Arc α r.next Y (glue r X Y) else Arc α r.next (glue r X Y) Y := by
  obtain ⟨g1, g2, g3, g4⟩ := h.glue_spec hI hu hs p1 p2
  have hc := hI.c_pos
  have hd : r.d = r.A - r.c := rfl
  by_cases hsw : r.d < r.c
  · rw [ite_eq_left hsw, Step.next_sw r hsw]
    refine ⟨h.Y0, h.Yv, fun m h1 h2 => (h.Yin m h1 h2).trans (by simp only; linarith), fun m hm => ?_,
      g1, g2, g3, fun l hl => ?_⟩
    · obtain ⟨n, hn⟩ := h.Yrep m hm
      exact ⟨n, by simp only; linear_combination hn⟩
    · obtain ⟨n, hn⟩ := g4 l hl
      exact ⟨n, by simp only; linear_combination hn⟩
  · rw [ite_eq_right hsw, Step.next_not r hsw]
    exact ⟨g1, g2, g3, g4, h.Y0, h.Yv, fun m h1 h2 => (h.Yin m h1 h2).trans (by simp only; linarith),
      h.Yrep⟩

/-! ### Symmetry and the sums G -/

theorem even_small {x : ℝ} {n : ℤ} (h : x = 2*n) (hx : |x| < 2) : x = 0 := by
  have h1 := abs_lt.1 hx
  have h2 : (-1:ℝ) < n := by linarith
  have h3 : (n:ℝ) < 1 := by linarith
  have h4 : n = 0 := by
    have a1 : -1 < n := by exact_mod_cast h2
    have a2 : n < 1 := by exact_mod_cast h3
    omega
  rw [h, h4]; simp

section Sym
variable {α : ℝ} {r : Step} {X Y : ℕ → ℝ} (h : Arc α r X Y) (hI : r.Inv) (hu : 1 ≤ r.u)
include h hI hu

theorem Arc.A_lt : r.A + r.c ≤ 1 := by
  have h3 := hI.det
  have h4 : (1:ℝ) ≤ r.u := by exact_mod_cast hu
  have h5 : (1:ℝ) ≤ r.v := by exact_mod_cast hI.v_pos
  have hc := hI.c_pos
  have hcA := hI.c_le
  nlinarith

theorem Arc.X_le {l : ℕ} (hl : l ≤ r.u) : |X l| ≤ 1 - r.A := by
  have hA := h.A_lt hI hu
  have hc := hI.c_pos
  rcases Nat.eq_zero_or_pos l with rfl | h1
  · rw [h.X0, abs_of_nonneg (by linarith)]
  · rcases hl.eq_or_lt with rfl | h2
    · rw [h.Xu, abs_neg, abs_of_nonneg (by linarith)]
    · exact (h.Xin l h1 h2).trans (by linarith)

theorem Arc.Y_le {m : ℕ} (hm : m ≤ r.v) : |Y m| ≤ 1 - r.c := by
  have hA := h.A_lt hI hu
  have hc := hI.c_pos
  have hcA := hI.c_le
  rcases Nat.eq_zero_or_pos m with rfl | h1
  · rw [h.Y0, abs_of_nonneg (by linarith)]
  · rcases hm.eq_or_lt with rfl | h2
    · rw [h.Yv, abs_neg, abs_of_nonneg (by linarith)]
    · exact (h.Yin m h1 h2).trans (by linarith)

theorem Arc.X_sym (hs : r.σ = 1 ∨ r.σ = -1) (p1 : ∃ m : ℤ, r.σ * r.A + r.u * α = m) {l : ℕ}
    (hl : l ≤ r.u) : X (r.u - l) = - X l := by
  obtain ⟨m1, p1⟩ := p1
  obtain ⟨n, hn⟩ := h.Xrep l hl
  obtain ⟨n', hn'⟩ := h.Xrep (r.u - l) (Nat.sub_le _ _)
  have b1 := abs_le.1 (h.X_le hI hu hl)
  have b2 := abs_le.1 (h.X_le hI hu (Nat.sub_le r.u l))
  have hA : 0 < r.A := hI.c_pos.trans_le hI.c_le
  rw [Nat.cast_sub hl] at hn'
  have e : r.σ * (X (r.u - l) + X l) = 2 * ((1 - m1 + n + n' : ℤ) : ℝ) := by
    push_cast; rw [← p1]; linear_combination hn + hn'
  have h0 : r.σ * (X (r.u - l) + X l) = 0 := by
    refine even_small e ?_
    have : |r.σ| = 1 := by rcases hs with hs | hs <;> rw [hs] <;> norm_num
    rw [abs_mul, this, one_mul, abs_lt]
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  have hs0 : r.σ ≠ 0 := by rcases hs with hs | hs <;> rw [hs] <;> norm_num
  have := (mul_eq_zero.1 h0).resolve_left hs0
  linarith

theorem Arc.Y_sym (hs : r.σ = 1 ∨ r.σ = -1) (p2 : ∃ m : ℤ, -r.σ * r.c + r.v * α = m) {l : ℕ}
    (hl : l ≤ r.v) : Y (r.v - l) = - Y l := by
  obtain ⟨m1, p2⟩ := p2
  obtain ⟨n, hn⟩ := h.Yrep l hl
  obtain ⟨n', hn'⟩ := h.Yrep (r.v - l) (Nat.sub_le _ _)
  have b1 := abs_le.1 (h.Y_le hI hu hl)
  have b2 := abs_le.1 (h.Y_le hI hu (Nat.sub_le r.v l))
  have hc : 0 < r.c := hI.c_pos
  rw [Nat.cast_sub hl] at hn'
  have e : -r.σ * (Y (r.v - l) + Y l) = 2 * ((1 - m1 + n + n' : ℤ) : ℝ) := by
    push_cast; rw [← p2]; linear_combination hn + hn'
  have h0 : -r.σ * (Y (r.v - l) + Y l) = 0 := by
    refine even_small e ?_
    have : |-r.σ| = 1 := by rcases hs with hs | hs <;> rw [hs] <;> norm_num
    rw [abs_mul, this, one_mul, abs_lt]
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  have hs0 : -r.σ ≠ 0 := by rcases hs with hs | hs <;> rw [hs] <;> norm_num
  have := (mul_eq_zero.1 h0).resolve_left hs0
  linarith

end Sym

/-- G(k) = Σ_l w_l cosh(πk X_l). -/
def Gs (X : ℕ → ℝ) (m : ℕ) (k : ℝ) : ℝ := trap (fun l => Ch (X l) k) m

/-- Shifting an odd list multiplies the sum by a cosh. -/
theorem Gs_shift {X : ℕ → ℝ} {m : ℕ} (hX : ∀ l, l ≤ m → X (m - l) = - X l) (c k : ℝ) :
    trap (fun l => Ch (X l + c) k) m = Ch c k * Gs X m k := by
  have h1 : trap (fun l => Real.sinh (π * X l * k)) m = 0 := trap_odd fun l hl => by
    rw [hX l hl, ← Real.sinh_neg]; congr 1; ring
  have h2 : (fun l => Ch (X l + c) k) = fun l => Ch c k * Ch (X l) k +
      Real.sinh (π*c*k) * Real.sinh (π * X l * k) := funext fun l => by
    unfold Ch
    rw [show π * (X l + c) * k = π * X l * k + π*c*k by ring, Real.cosh_add]; ring
  rw [h2, trap_add, trap_mul, trap_mul, h1]
  unfold Gs; ring

/-- (7.11), first identity: G_D = C_c G_u + C_A G_v - 2 sinh(πk) sinh(πkd). -/
theorem Arc.merge {α : ℝ} {r : Step} {X Y : ℕ → ℝ} (h : Arc α r X Y) (hI : r.Inv)
    (hu : 1 ≤ r.u) (hs : r.σ = 1 ∨ r.σ = -1)
    (p1 : ∃ m : ℤ, r.σ * r.A + r.u * α = m) (p2 : ∃ m : ℤ, -r.σ * r.c + r.v * α = m) (k : ℝ) :
    Gs (glue r X Y) (r.u + r.v) k = Ch r.c k * Gs X r.u k + Ch r.A k * Gs Y r.v k -
      2 * Real.sinh (π*k) * Real.sinh (π*r.d*k) := by
  have hd : r.d = r.A - r.c := rfl
  have e1 : trap (fun l => Ch (glue r X Y l) k) r.u = Ch r.c k * Gs X r.u k := by
    rw [← Gs_shift (fun l hl => h.X_sym hI hu hs p1 hl) r.c k]
    exact trap_congr fun l hl => by unfold glue; rw [ite_eq_left hl]
  have e2 : trap (fun m => Ch (glue r X Y (r.u + m)) k) r.v =
      trap (fun m => Ch (-Y m + r.A) k) r.v + (Ch (-(1 - r.d)) k - Ch (1 + r.d) k) := by
    have h2 : ∀ m, m < r.v → Ch (glue r X Y (r.u + m)) k = Ch (-Y m + r.A) k := by
      intro m hm
      rcases Nat.eq_zero_or_pos m with rfl | h1
      · have : glue r X Y (r.u + 0) = -Y 0 + r.A := by
          rw [add_zero, glue_left le_rfl, h.Xu, h.Y0]; ring
        rw [this]
      · rw [glue_right h1 hm]; congr 1; ring
    have h3 : trap (fun m => Ch (glue r X Y (r.u + m)) k) r.v =
        trap (fun m => Ch (-Y m + r.A) k) r.v +
          (Ch (glue r X Y (r.u + r.v)) k - Ch (-Y r.v + r.A) k) :=
      trap_last (h := fun m => Ch (glue r X Y (r.u + m)) k)
        (h' := fun m => Ch (-Y m + r.A) k) hI.v_pos h2
    have h4 : -Y r.v + r.A = 1 + r.d := by rw [h.Yv, hd]; ring
    rw [glue_last hI.v_pos, h4] at h3
    exact h3
  have e3 : trap (fun m => Ch (-Y m + r.A) k) r.v = Ch r.A k * Gs Y r.v k := by
    have h5 : ∀ l, l ≤ r.v → (fun m => -Y m) (r.v - l) = - (fun m => -Y m) l := fun l hl => by
      change -Y (r.v - l) = - -Y l
      rw [h.Y_sym hI hu hs p2 hl]
    have h6 : trap (fun m => Ch (-Y m + r.A) k) r.v = Ch r.A k * Gs (fun m => -Y m) r.v k :=
      Gs_shift h5 r.A k
    have h7 : Gs (fun m => -Y m) r.v k = Gs Y r.v k := by
      unfold Gs
      refine trap_congr fun l _ => ?_
      change Ch (-Y l) k = Ch (Y l) k
      unfold Ch
      rw [← Real.cosh_neg]; congr 1; ring
    rw [h6, h7]
  have e4 : Ch (-(1 - r.d)) k - Ch (1 + r.d) k = - (2 * Real.sinh (π*k) * Real.sinh (π*r.d*k)) := by
    unfold Ch
    rw [show π * -(1 - r.d) * k = π*r.d*k - π*k by ring, show π * (1 + r.d) * k = π*r.d*k + π*k by ring,
      Real.cosh_add, Real.cosh_sub]
    ring
  unfold Gs
  rw [trap_split, e1, e2, e3, e4]
  unfold Gs; ring

/-- (7.11), second identity: S_c G_u + S_A G_v = 2 C_d, written with sinh. -/
def Pair2 (r : Step) (X Y : ℕ → ℝ) (k : ℝ) : Prop :=
  Real.sinh (π*r.c*k) * Gs X r.u k + Real.sinh (π*r.A*k) * Gs Y r.v k =
    2 * Real.sinh (π*k) * Ch r.d k

theorem Pair2.next {α : ℝ} {r : Step} {X Y : ℕ → ℝ} (h : Arc α r X Y) (hI : r.Inv)
    (hu : 1 ≤ r.u) (hs : r.σ = 1 ∨ r.σ = -1)
    (p1 : ∃ m : ℤ, r.σ * r.A + r.u * α = m) (p2 : ∃ m : ℤ, -r.σ * r.c + r.v * α = m) {k : ℝ}
    (hP : Pair2 r X Y k) : Real.sinh (π*r.c*k) * Gs (glue r X Y) (r.u + r.v) k +
      Real.sinh (π*r.d*k) * Gs Y r.v k = 2 * Real.sinh (π*k) * Ch (r.c - r.d) k := by
  rw [h.merge hI hu hs p1 p2 k]
  unfold Pair2 at hP
  have hd : r.d = r.A - r.c := rfl
  unfold Ch at hP ⊢
  rw [show π * r.A * k = π*r.c*k + π*r.d*k by rw [hd]; ring, Real.sinh_add] at hP
  rw [show π * r.A * k = π*r.c*k + π*r.d*k by rw [hd]; ring,
    show π * (r.c - r.d) * k = π*r.c*k - π*r.d*k by ring, Real.cosh_add, Real.cosh_sub]
  have h1 := Real.cosh_sq (π*r.c*k)
  linear_combination Real.cosh (π*r.c*k) * hP - (Real.sinh (π*r.d*k) * Gs Y r.v k) * h1

#print axioms Arc.next
#print axioms Arc.merge
#print axioms Pair2.next
end XXZ.AnnalsGibbs.TBA.Plane
end
