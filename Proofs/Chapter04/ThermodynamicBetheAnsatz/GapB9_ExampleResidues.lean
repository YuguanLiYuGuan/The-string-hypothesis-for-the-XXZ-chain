import AnnalsGibbs.ClaudeTBAGapC4

/-!
The remaining statements of Section 4.3 (08_arithmetic.tex): the modulus of the site factor, the walk in the proof of Lemma 4.4,
the vertices of an arc, the example α = 3/7, and the records as best one-sided approximations.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Set
open scoped Real

namespace XXZ.AnnalsGibbs.TBA.Plane
variable {α : ℝ} {J : ℕ}

/-! ### The site factor -/

/-- |sinh((x + iθ)/2)|² = (cosh x - cos θ)/2 (08_arithmetic.tex:5-6). -/
theorem site_sq (x θ : ℝ) : ‖Raw.phiH (x + θ * Complex.I)‖ ^ 2 = (Real.cosh x - Real.cos θ) / 2 := by
  have e : ((x:ℂ) + θ * Complex.I) / 2 = ((x/2 : ℝ) : ℂ) + ((θ/2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h1 : Complex.sinh (((x:ℂ) + θ * Complex.I) / 2) =
      ((Real.sinh (x/2) * Real.cos (θ/2) : ℝ) : ℂ) + ((Real.cosh (x/2) * Real.sin (θ/2) : ℝ) : ℂ) * Complex.I := by
    rw [e, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    push_cast; ring
  have h2 : Real.cosh x = 2 * Real.sinh (x/2) ^ 2 + 1 := by
    have h3 := Real.cosh_two_mul (x/2)
    have h4 := Real.cosh_sq (x/2)
    rw [show 2 * (x/2) = x by ring] at h3
    linarith
  have h5 : Real.cos θ = 1 - 2 * Real.sin (θ/2) ^ 2 := by
    have h3 := Real.cos_two_mul (θ/2)
    have h4 := Real.sin_sq_add_cos_sq (θ/2)
    rw [show 2 * (θ/2) = θ by ring] at h3
    linarith
  unfold Raw.phiH
  rw [h1, Complex.sq_norm, Complex.normSq_add_mul_I, h2, h5, mul_pow, mul_pow, Real.cosh_sq, Real.cos_sq']
  ring

/-- The modulus of the site factor is largest exactly at θ = π modulo 2π. -/
theorem site_max (x θ : ℝ) : ‖Raw.phiH (x + θ * Complex.I)‖ ≤ ‖Raw.phiH (x + π * Complex.I)‖ ∧
    (‖Raw.phiH (x + θ * Complex.I)‖ = ‖Raw.phiH (x + π * Complex.I)‖ ↔ ∃ n : ℤ, θ = π + 2 * π * n) := by
  have h1 := site_sq x θ
  have h2 := site_sq x π
  rw [Real.cos_pi] at h2
  have h3 := Real.neg_one_le_cos θ
  refine ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [h1, h2]; linarith), ?_⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h1, h2]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.1 (show Real.cos θ = -1 by linarith)
    exact ⟨k, by rw [← hk]; ring⟩
  · rintro ⟨n, rfl⟩
    rw [show π + 2 * π * n = π + n * (2 * π) by ring, Real.cos_add_int_mul_two_pi, Real.cos_pi]

/-- The modulus decreases with the distance of the angle from π. -/
theorem site_lt (x θ θ' : ℝ) :
    ‖Raw.phiH (x + θ' * Complex.I)‖ < ‖Raw.phiH (x + θ * Complex.I)‖ ↔ dpi θ < dpi θ' := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), site_sq, site_sq, ← Ang.cos_lt_iff]
  constructor <;> intro h <;> linarith

/-! ### The walk from -t -/

/-- The residue d_m = {-σmα}. -/
def resd (α σ : ℝ) (m : ℕ) : ℝ := Int.fract (-(σ * m * α))

theorem resd_int (α σ : ℝ) (m : ℕ) : ∃ n : ℤ, resd α σ m + σ * m * α = n :=
  ⟨-⌊-(σ * m * α)⌋, by unfold resd Int.fract; push_cast; ring⟩

/-- After m steps of size 2πα from -t, t = π(1 - σA), the offset from π is σπ(A - 2d_m) modulo 2π (08_arithmetic.tex:67-69). -/
theorem walk_offset {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (α A : ℝ) (m : ℕ) :
    ∃ n : ℤ, -(π * (1 - σ * A)) + 2 * m * (π * α) = π + σ * π * (A - 2 * resd α σ m) + 2 * π * n := by
  obtain ⟨k, hk⟩ := resd_int α σ m
  rcases hσ with rfl | rfl
  · exact ⟨k - 1, by push_cast; rw [← hk]; ring⟩
  · exact ⟨-k - 1, by push_cast; rw [← hk]; ring⟩

/-- The distance from π after m steps exceeds πA exactly if d_m > A. -/
theorem walk_dist {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {A : ℝ} (h0 : 0 < A) (h1 : A < 1) (α : ℝ) (m : ℕ) :
    π * A < dpi (-(π * (1 - σ * A)) + 2 * m * (π * α)) ↔ A < resd α σ m := by
  have hπ := Real.pi_pos
  obtain ⟨n, hn⟩ := walk_offset hσ α A m
  have d0 : 0 ≤ resd α σ m := Int.fract_nonneg _
  have d1 : resd α σ m < 1 := Int.fract_lt_one _
  rw [hn]
  have hs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  by_cases h : -1 ≤ A - 2 * resd α σ m
  · have h2 : |A - 2 * resd α σ m| ≤ 1 := abs_le.2 ⟨h, by linarith⟩
    have e : |σ * π * (A - 2 * resd α σ m)| = π * |A - 2 * resd α σ m| := by
      rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos hπ]
    rw [Ang.dpi_offset (by rw [e]; exact mul_le_of_le_one_right hπ.le h2) n, e, mul_lt_mul_iff_right₀ hπ, lt_abs]
    constructor
    · rintro (h3 | h3) <;> linarith
    · intro h3; right; linarith
  · have h2 : |A - 2 * resd α σ m + 2| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have e : |σ * π * (A - 2 * resd α σ m + 2)| = π * |A - 2 * resd α σ m + 2| := by
      rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos hπ]
    have e2 : ∃ n' : ℤ, π + σ * π * (A - 2 * resd α σ m) + 2 * π * n = π + σ * π * (A - 2 * resd α σ m + 2) + 2 * π * n' := by
      rcases hσ with rfl | rfl
      · exact ⟨n - 1, by push_cast; ring⟩
      · exact ⟨n + 1, by push_cast; ring⟩
    obtain ⟨n', hn'⟩ := e2
    rw [hn', Ang.dpi_offset (by rw [e]; exact mul_le_of_le_one_right hπ.le h2) n', e, mul_lt_mul_iff_right₀ hπ,
      abs_of_nonneg (by linarith)]
    constructor <;> intro h3 <;> linarith

/-- **The walk of the proof of Lemma 4.4** (08_arithmetic.tex:69-71): it reaches t after u steps with all intervening distances
from π strictly larger exactly if d_u = A and d_m > A for 0 < m < u. -/
theorem walk_iff {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {A : ℝ} (h0 : 0 < A) (h1 : A < 1) (α : ℝ) (u : ℕ) :
    ((∃ n : ℤ, -(π * (1 - σ * A)) + 2 * u * (π * α) = π * (1 - σ * A) + 2 * π * n) ∧
      ∀ m : ℕ, 0 < m → m < u → dpi (π * (1 - σ * A)) < dpi (-(π * (1 - σ * A)) + 2 * m * (π * α))) ↔
        resd α σ u = A ∧ ∀ m : ℕ, 0 < m → m < u → A < resd α σ m := by
  have hπ := Real.pi_pos
  rw [dpi_tie h0.le h1.le hσ]
  refine and_congr ?_ (forall_congr' fun m => forall_congr' fun _ => forall_congr' fun _ => walk_dist hσ h0 h1 α m)
  obtain ⟨n, hn⟩ := walk_offset hσ α A u
  have d0 : 0 ≤ resd α σ u := Int.fract_nonneg _
  have d1 : resd α σ u < 1 := Int.fract_lt_one _
  rw [hn]
  constructor
  · rintro ⟨k, hk⟩
    have h2 : σ * (A - resd α σ u) = ((k - n : ℤ) : ℝ) := by
      have : (2 * π) * (σ * (A - resd α σ u)) = (2 * π) * ((k - n : ℤ) : ℝ) := by push_cast; linarith
      exact mul_left_cancel₀ (by positivity) this
    have h3 : |σ * (A - resd α σ u)| < 1 := by
      have hs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
      rw [abs_mul, hs, one_mul]
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    rw [h2, ← Int.cast_abs] at h3
    have h4 : k - n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
    rw [h4, Int.cast_zero, mul_eq_zero] at h2
    rcases h2 with h2 | h2
    · rcases hσ with rfl | rfl <;> norm_num at h2
    · linarith
  · intro h2
    exact ⟨n, by rw [h2]; ring⟩

/-- **The first improvement** (08_arithmetic.tex:79-82): for m > 0 and -B < D < A both coefficients of a point
(m, D) = c(u, A) + e(v, -B) of the lattice (4.16) are positive.  Hence m ≥ u + v, with equality only for D = A - B. -/
theorem lattice_coeff {j : ℕ} (hj : 1 ≤ j) (hI : (row α j).Inv) {m c e : ℤ} {D : ℝ} (h0 : 0 < m)
    (hm : m = c * (row α j).u + e * (row α j).v) (hD : D = c * (row α j).A - e * (row α j).c)
    (h1 : -(row α j).c < D) (h2 : D < (row α j).A) :
    1 ≤ c ∧ 1 ≤ e ∧ ((row α j).u + (row α j).v : ℤ) ≤ m ∧
      (m = (row α j).u + (row α j).v → D = (row α j).A - (row α j).c) := by
  have hc := hI.c_pos
  have hA := hc.trans_le hI.c_le
  have hv : (1:ℤ) ≤ (row α j).v := by exact_mod_cast hI.v_pos
  have hu : (1:ℤ) ≤ (row α j).u := by exact_mod_cast u_pos α j hj
  have hc1 : 1 ≤ c := by
    by_contra h3
    have h4 : c ≤ 0 := by omega
    have h5 : 1 ≤ e := by
      by_contra h6
      have := mul_nonpos_of_nonpos_of_nonneg h4 (by omega : (0:ℤ) ≤ (row α j).u)
      have := mul_nonpos_of_nonpos_of_nonneg (by omega : e ≤ 0) (by omega : (0:ℤ) ≤ (row α j).v)
      omega
    have h7 : (1:ℝ) ≤ e := by exact_mod_cast h5
    have h8 : (c:ℝ) ≤ 0 := by exact_mod_cast h4
    rw [hD] at h1; nlinarith
  have he1 : 1 ≤ e := by
    by_contra h3
    have h7 : (1:ℝ) ≤ c := by exact_mod_cast hc1
    have h8 : (e:ℝ) ≤ 0 := by exact_mod_cast (by omega : e ≤ 0)
    rw [hD] at h2; nlinarith
  refine ⟨hc1, he1, by rw [hm]; nlinarith, fun h3 => ?_⟩
  have h4 : c = 1 ∧ e = 1 := by
    have h5 : (c - 1) * (row α j).u + (e - 1) * (row α j).v = 0 := by linarith
    have h6 := mul_nonneg (by omega : 0 ≤ c - 1) (by omega : (0:ℤ) ≤ (row α j).u)
    have h7 := mul_nonneg (by omega : 0 ≤ e - 1) (by omega : (0:ℤ) ≤ (row α j).v)
    have h8 : (c - 1) * (row α j).u = 0 := by linarith
    have h9 : (e - 1) * (row α j).v = 0 := by linarith
    rcases mul_eq_zero.1 h8 with a | a <;> rcases mul_eq_zero.1 h9 with b | b <;> omega
  rw [hD, h4.1, h4.2]; push_cast; ring

/-- **The offsets inside the arc of D = u + v** (08_arithmetic.tex:88-96): A ≤ d_m ≤ 1 - B and
-2 + A + B ≤ A - B - 2d_m ≤ -A - B for 0 < m < u + v. -/
theorem offset_range {j : ℕ} (hI : (row α j).Inv) {m : ℕ} (h0 : 0 < m) (h1 : m < (row α j).u + (row α j).v) :
    ((row α j).A ≤ resd α (row α j).σ m ∧ resd α (row α j).σ m ≤ 1 - (row α j).c) ∧
      -2 + (row α j).A + (row α j).c ≤ (row α j).A - (row α j).c - 2 * resd α (row α j).σ m ∧
      (row α j).A - (row α j).c - 2 * resd α (row α j).σ m ≤ -(row α j).A - (row α j).c := by
  obtain ⟨a, b⟩ := residue_range hI (m := (m:ℤ)) (D := resd α (row α j).σ m) (by exact_mod_cast h0) (by exact_mod_cast h1)
    (by obtain ⟨n, hn⟩ := resd_int α (row α j).σ m; exact ⟨n, by rw [← hn, Int.cast_natCast]⟩)
    (Int.fract_nonneg _) (Int.fract_lt_one _)
  exact ⟨⟨a, b⟩, by linarith, by linarith⟩

/-! ### The arc of a triple -/

/-- **The arc J_U** (08_arithmetic.tex:42-44): its edges are e_k = -t + 2kπα, 0 ≤ k ≤ u, with e_0 = -t and e_u = t modulo 2π, and
the vertex θ_{U,r}, 1 ≤ r ≤ u, is the midpoint of e_{r-1} and e_r. -/
theorem arc_vertices (α : ℝ) (i : Species) :
    (∃ n : ℤ, -(π * (1 - i.sg α * i.wid α)) + 2 * i.len α * (π * α) = π * (1 - i.sg α * i.wid α) + 2 * π * n) ∧
      ∀ r : ℕ, 1 ≤ r → -(π * (1 - i.sg α * i.wid α)) + (2*r-1) * (π * α) =
        ((-(π * (1 - i.sg α * i.wid α)) + 2 * ((r-1 : ℕ) : ℝ) * (π * α)) +
          (-(π * (1 - i.sg α * i.wid α)) + 2 * r * (π * α))) / 2 := by
  constructor
  · obtain ⟨m, hm⟩ := i.phase_int (α := α)
    unfold Species.phase at hm
    exact ⟨-m, by push_cast; linear_combination (-2) * hm⟩
  · intro r hr
    push_cast [Nat.cast_sub hr]
    ring

/-! ### The example α = 3/7 -/

/-- 08_arithmetic.tex:12-33, angles in units of π/7: the shift is 6 modulo 14, the residues of ∓3m modulo 7, the length and
residue on replacement in each row, and the congruences of the last two lengths. -/
theorem example_residues : 2 * (π * (3/7)) = 6 * (π/7) ∧ 2 * π = 14 * (π/7) ∧
    ((-(3*1)) % 7 = (4:ℤ) ∧ (3*1) % 7 = (3:ℤ) ∧ (-(3*2)) % 7 = (1:ℤ) ∧ (3*3) % 7 = (2:ℤ) ∧ (3*5) % 7 = (1:ℤ)) ∧
    (((row (3/7) 1).u + (row (3/7) 1).v = 2 ∧ (row (3/7) 1).d = 1/7) ∧
      ((row (3/7) 2).u + (row (3/7) 2).v = 3 ∧ (row (3/7) 2).d = 2/7) ∧
      ((row (3/7) 3).u + (row (3/7) 3).v = 5 ∧ (row (3/7) 3).d = 1/7) ∧ (row (3/7) 4).d = 0) ∧
    3 * 5 ≡ 1 [ZMOD 7] ∧ 3 * 2 ≡ -1 [ZMOD 7] := by
  obtain ⟨h1, h2, h3, h4, -⟩ := table_three_sevenths
  refine ⟨by ring, by ring, by decide, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, by decide, by decide⟩
  · rw [h1]; rfl
  · rw [h1]; norm_num [Step.d]
  · rw [h2]; rfl
  · rw [h2]; norm_num [Step.d]
  · rw [h3]; rfl
  · rw [h3]; norm_num [Step.d]
  · rw [h4]; norm_num [Step.d]

/-- 08_arithmetic.tex:30-33: the arc of length five runs from the edge 6 to the edge -6 through the vertices -5, 1, 7, -1, 5, and
the arc of length one with negative sign has the vertex 7 as well.  Angles are in units of π/7 and modulo 14. -/
theorem example_arc : (row (3/7) 4).u = 5 ∧ (row (3/7) 2).u = 1 ∧ (row (3/7) 2).σ = -1 ∧
    -tU (3/7) 4 = 6 * (π/7) + 2 * π * ((-1 : ℤ) : ℝ) ∧ tU (3/7) 4 = -6 * (π/7) + 2 * π * ((1 : ℤ) : ℝ) ∧
    thU (3/7) 4 1 = -5 * (π/7) ∧ thU (3/7) 4 2 = 1 * (π/7) ∧ thU (3/7) 4 3 = 7 * (π/7) ∧
    thU (3/7) 4 4 = -1 * (π/7) + 2 * π * ((1 : ℤ) : ℝ) ∧ thU (3/7) 4 5 = 5 * (π/7) + 2 * π * ((1 : ℤ) : ℝ) ∧
    thU (3/7) 2 1 = 7 * (π/7) + 2 * π * ((-1 : ℤ) : ℝ) := by
  obtain ⟨-, h2, -, h4, -⟩ := table_three_sevenths
  unfold thU tU
  rw [h2, h4]
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring

/-! ### Records and best approximations -/

/-- The pair (q, p) is a best lower approximation of the second kind of x: 0 ≤ qx - p < q'x - p' for all other pairs with
1 ≤ q' ≤ q and p' ≤ q'x. -/
def BestLower (x : ℝ) (q : ℕ) (p : ℤ) : Prop :=
  1 ≤ q ∧ (p:ℝ) ≤ q * x ∧ ∀ (q' : ℕ) (p' : ℤ), 1 ≤ q' → q' ≤ q → (p':ℝ) ≤ q' * x → (q', p') ≠ (q, p) →
    q * x - p < q' * x - p'

/-- The same from above: 0 ≤ p - qx < p' - q'x. -/
def BestUpper (x : ℝ) (q : ℕ) (p : ℤ) : Prop :=
  1 ≤ q ∧ q * x ≤ (p:ℝ) ∧ ∀ (q' : ℕ) (p' : ℤ), 1 ≤ q' → q' ≤ q → q' * x ≤ (p':ℝ) → (q', p') ≠ (q, p) →
    p - q * x < p' - q' * x

theorem bestUpper_iff (x : ℝ) (q : ℕ) (p : ℤ) : BestUpper x q p ↔ BestLower (-x) q (-p) := by
  unfold BestUpper BestLower
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · push_cast; constructor <;> intro h <;> linarith
  · constructor
    · intro h q' p' a b c d
      have h1 := h q' (-p') a b (by push_cast; linarith) fun e => d (by
        rw [Prod.mk.injEq] at e ⊢; exact ⟨e.1, by rw [← e.2, neg_neg]⟩)
      push_cast at h1 ⊢; linarith
    · intro h q' p' a b c d
      have h1 := h q' (-p') a b (by push_cast; linarith) fun e => d (by
        rw [Prod.mk.injEq] at e ⊢; exact ⟨e.1, by have := e.2; omega⟩)
      push_cast at h1 ⊢; linarith

/-- (q, p) is a best lower approximation of the second kind exactly if p = ⌊qx⌋ and {qx} is smaller than all {q'x}, 0 < q' < q. -/
theorem bestLower_iff (x : ℝ) (q : ℕ) (p : ℤ) : BestLower x q p ↔
    1 ≤ q ∧ p = ⌊q * x⌋ ∧ ∀ q' : ℕ, 0 < q' → q' < q → Int.fract (q * x) < Int.fract (q' * x) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hp : p = ⌊q * x⌋ := by
      by_contra hne
      have h4 := h3 q ⌊q * x⌋ h1 le_rfl (Int.floor_le _) fun e => hne (by rw [Prod.mk.injEq] at e; exact e.2.symm)
      have h5 : (p:ℝ) ≤ ⌊q * x⌋ := by exact_mod_cast Int.le_floor.2 h2
      linarith
    refine ⟨h1, hp, fun q' a b => ?_⟩
    have h4 := h3 q' ⌊q' * x⌋ a b.le (Int.floor_le _) fun e => by rw [Prod.mk.injEq] at e; omega
    rw [hp] at h4
    exact h4
  · rintro ⟨h1, rfl, h3⟩
    refine ⟨h1, Int.floor_le _, fun q' p' a b c d => ?_⟩
    have h5 : (p':ℝ) ≤ ⌊q' * x⌋ := by exact_mod_cast Int.le_floor.2 c
    rcases b.lt_or_eq with h4 | h4
    · have h6 : Int.fract (q * x) < q' * x - ⌊q' * x⌋ := h3 q' a h4
      change Int.fract (q * x) < _
      linarith
    · subst h4
      have h6 : p' < ⌊q' * x⌋ := lt_of_le_of_ne (Int.le_floor.2 c) fun e => d (by rw [e])
      have h7 : (p':ℝ) < ⌊q' * x⌋ := by exact_mod_cast h6
      linarith

/-- **Records and best approximations** (08_arithmetic.tex:46-50): A = {mα} > 0 is a record value of {kα} exactly if (m, p) with
A = mα - p is a best lower approximation of the second kind of α, and A = {-mα} > 0 is one of {-kα} exactly if (m, p) with
A = p - mα is a best upper approximation. -/
theorem rec_iff_best (α : ℝ) (m : ℕ) (A : ℝ) :
    (Rec α m A (-1) ↔ 0 < A ∧ ∃ p : ℤ, A = m * α - p ∧ BestLower α m p) ∧
      (Rec α m A 1 ↔ 0 < A ∧ ∃ p : ℤ, A = p - m * α ∧ BestUpper α m p) := by
  -- both statements from the one for the residues of x = -ςα
  have key : ∀ x : ℝ, (0 < A ∧ (1 ≤ m ∧ A < 1 ∧ (∃ n : ℤ, A - m * x = n) ∧
      ∀ k : ℕ, 0 < k → k < m → ∀ D : ℝ, 0 ≤ D → D ≤ A → ¬ ∃ n : ℤ, D - k * x = n)) ↔
        0 < A ∧ ∃ p : ℤ, A = m * x - p ∧ BestLower x m p := fun x => by
    refine and_congr_right fun hA => ?_
    constructor
    · rintro ⟨h1, h2, ⟨n, hn⟩, h3⟩
      have hf : ⌊m * x⌋ = -n := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      have hfr : Int.fract (m * x) = A := by unfold Int.fract; rw [hf]; push_cast; linarith
      refine ⟨-n, by push_cast; linarith, (bestLower_iff _ _ _).2 ⟨h1, hf.symm, fun k a b => ?_⟩⟩
      rw [hfr]
      by_contra h4
      exact h3 k a b (Int.fract (k * x)) (Int.fract_nonneg _) (not_lt.1 h4) ⟨-⌊k * x⌋, by unfold Int.fract; push_cast; ring⟩
    · rintro ⟨p, h1, h2⟩
      obtain ⟨h3, h4, h5⟩ := (bestLower_iff _ _ _).1 h2
      have hfr : Int.fract (m * x) = A := by unfold Int.fract; rw [← h4, h1]
      refine ⟨h3, by rw [← hfr]; exact Int.fract_lt_one _, ⟨-p, by push_cast; linarith⟩, fun k a b D d0 d1 => ?_⟩
      rintro ⟨n, hn⟩
      have h6 := h5 k a b
      rw [hfr] at h6
      have h7 : ⌊k * x⌋ = -n := by
        have h8 : D < 1 := d1.trans_lt (h6.trans (Int.fract_lt_one _))
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      have h8 : Int.fract (k * x) = D := by unfold Int.fract; rw [h7]; push_cast; linarith
      linarith
  have conv : ∀ ς x : ℝ, (ς = 1 ∨ ς = -1) → x = -(ς * α) → (Rec α m A ς ↔ 0 < A ∧ (1 ≤ m ∧ A < 1 ∧ (∃ n : ℤ, A - m * x = n) ∧
      ∀ k : ℕ, 0 < k → k < m → ∀ D : ℝ, 0 ≤ D → D ≤ A → ¬ ∃ n : ℤ, D - k * x = n)) := fun ς x hς hx => by
    have e : ∀ (D : ℝ) (k : ℕ), D - k * x = D + ς * k * α := fun D k => by rw [hx]; ring
    simp only [e]
    exact ⟨fun h => ⟨h.A_pos, h.pos, h.A_lt, h.int, h.lt⟩, fun h => ⟨h.2.1, hς, h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
  constructor
  · rw [conv (-1) α (Or.inr rfl) (by ring), key]
  · rw [conv 1 (-α) (Or.inl rfl) (by ring), key]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨p, h1, h2⟩
      exact ⟨-p, by rw [h1]; push_cast; ring, (bestUpper_iff _ _ _).2 (by rwa [neg_neg])⟩
    · rintro ⟨p, h1, h2⟩
      exact ⟨-p, by rw [h1]; push_cast; ring, (bestUpper_iff _ _ _).1 h2⟩

#print axioms site_sq
#print axioms walk_iff
#print axioms offset_range
#print axioms lattice_coeff
#print axioms example_arc
#print axioms rec_iff_best
end XXZ.AnnalsGibbs.TBA.Plane
end
