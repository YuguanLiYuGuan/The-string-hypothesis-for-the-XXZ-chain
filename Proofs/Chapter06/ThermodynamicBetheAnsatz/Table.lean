import AnnalsGibbs.ClaudeTBAChi
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
The table of Definition `def:rows` and its constant solution.

A stage consists of two triples U = (u, A, σ) and V = (v, c, -σ) with A ≥ c.  Row j of the
table is recorded at stage j.  If A > c the triple U becomes (u+v, A-c, σ) and the triples are
ordered again by decreasing remainder.  If A = c the table ends.
-/

noncomputable section
open scoped ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane

/-- The two triples U = (u, A, σ), V = (v, c, -σ) of a stage. -/
structure Step where
  u : ℕ
  A : ℝ
  σ : ℝ
  v : ℕ
  c : ℝ

namespace Step
variable (r : Step)

/-- d = A - c. -/
def d : ℝ := r.A - r.c

/-- The triples are interchanged: 0 < d < c. -/
def sw : Prop := 0 < r.d ∧ r.d < r.c

open Classical in
/-- Replace U by (u+v, A-c, σ) and order by decreasing remainder. -/
def next : Step :=
  if r.d < r.c then ⟨r.v, r.c, -r.σ, r.u + r.v, r.d⟩ else ⟨r.u + r.v, r.d, r.σ, r.v, r.c⟩

theorem next_sw (h : r.d < r.c) : r.next = ⟨r.v, r.c, -r.σ, r.u + r.v, r.d⟩ := ite_eq_left h
theorem next_not (h : ¬ r.d < r.c) : r.next = ⟨r.u + r.v, r.d, r.σ, r.v, r.c⟩ := ite_eq_right h

theorem next_c : r.next.c = min r.c r.d := by
  by_cases h : r.d < r.c
  · rw [next_sw r h, min_eq_right h.le]
  · rw [next_not r h, min_eq_left (not_lt.1 h)]

theorem next_A : r.next.A = max r.c r.d := by
  by_cases h : r.d < r.c
  · rw [next_sw r h, max_eq_left h.le]
  · rw [next_not r h, max_eq_right (not_lt.1 h)]

theorem next_d : r.next.d = |r.c - r.d| := by
  rw [d, next_A, next_c, max_sub_min_eq_abs']

/-- The invariants of the subtraction. -/
structure Inv : Prop where
  c_pos : 0 < r.c
  c_le : r.c ≤ r.A
  det : r.u * r.c + r.v * r.A = 1
  v_pos : 1 ≤ r.v

variable {r}

theorem Inv.d_nonneg (h : r.Inv) : 0 ≤ r.d := sub_nonneg.2 h.c_le

theorem Inv.next (h : r.Inv) (hd : 0 < r.d) : r.next.Inv := by
  have h1 := h.det
  by_cases hs : r.d < r.c
  · rw [next_sw r hs]
    refine ⟨hd, hs.le, ?_, le_add_left h.v_pos⟩
    simp only [d]; push_cast; linarith
  · rw [next_not r hs]
    refine ⟨h.c_pos, not_lt.1 hs, ?_, h.v_pos⟩
    simp only [d]; push_cast; linarith

theorem Inv.A_le (h : r.Inv) : r.A ≤ 1 := by
  have h1 := h.det
  have h2 : (1:ℝ) ≤ r.v := by exact_mod_cast h.v_pos
  have h3 : 0 ≤ (r.u:ℝ) * r.c := mul_nonneg (Nat.cast_nonneg _) h.c_pos.le
  have h4 : r.A ≤ r.v * r.A := le_mul_of_one_le_left (h.c_pos.le.trans h.c_le) h2
  linarith

end Step

/-- The initial pair (1, 1-α, +1), (1, α, -1). -/
def start (α : ℝ) : Step := ⟨1, 1-α, 1, 1, α⟩

/-- Stage j of the table, for j ≥ 1.  Stage 0 is the formal pair (0, 1, +1), (1, α, -1). -/
def row (α : ℝ) : ℕ → Step
  | 0 => ⟨0, 1, 1, 1, α⟩
  | 1 => start α
  | n+2 => (row α (n+1)).next

theorem row_one (α : ℝ) : row α 1 = start α := rfl

theorem row_succ {α : ℝ} (h : α ≤ 1/2) (n : ℕ) : row α (n+1) = (row α n).next := by
  cases n with
  | zero =>
    have h1 : ¬ (row α 0).d < (row α 0).c := by
      change ¬ (1 - α < α); linarith
    rw [Step.next_not _ h1]
    rfl
  | succ n => rfl

/-- Stages 1, …, J exist: 0 < α ≤ 1/2 and all differences before J are positive.  The table is
complete when the last difference vanishes. -/
structure Adm (α : ℝ) (J : ℕ) : Prop where
  pos : 0 < α
  le_half : α ≤ 1/2
  one_le : 1 ≤ J
  d_pos : ∀ j, 1 ≤ j → j < J → 0 < (row α j).d

/-- The table is complete with J rows: the remainders agree for the first time at stage J. -/
structure Complete (α : ℝ) (J : ℕ) : Prop extends Adm α J where
  d_last : (row α J).d = 0

variable {α : ℝ} {J : ℕ}

theorem row_zero_inv (h0 : 0 < α) (h : α ≤ 1/2) : (row α 0).Inv := by
  refine ⟨h0, by change α ≤ 1; linarith, ?_, le_rfl⟩
  change ((0:ℕ):ℝ) * α + ((1:ℕ):ℝ) * 1 = 1
  norm_num

theorem row_zero_d (h : α ≤ 1/2) : 0 < (row α 0).d := by change 0 < 1 - α; linarith

theorem Adm.d_pos' (h : Adm α J) {j : ℕ} (hj : j < J) : 0 < (row α j).d := by
  rcases Nat.eq_zero_or_pos j with rfl | h1
  · exact row_zero_d h.le_half
  · exact h.d_pos j h1 hj

theorem Adm.inv (h : Adm α J) : ∀ j, j ≤ J → (row α j).Inv := by
  intro j
  induction j with
  | zero => intro _; exact row_zero_inv h.pos h.le_half
  | succ j ih =>
    intro hj
    rw [row_succ h.le_half]
    exact (ih (by omega)).next (h.d_pos' (by omega))

theorem Adm.mono (h : Adm α J) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ J) : Adm α i :=
  ⟨h.pos, h.le_half, h1, fun j hj hji => h.d_pos j hj (by omega)⟩

theorem sg_sq (α : ℝ) : ∀ j, (row α j).σ * (row α j).σ = 1
  | 0 => mul_one 1
  | 1 => mul_one 1
  | n+2 => by
    have ih := sg_sq α (n+1)
    change (row α (n+1)).next.σ * (row α (n+1)).next.σ = 1
    by_cases hs : (row α (n+1)).d < (row α (n+1)).c
    · rw [Step.next_sw _ hs]; simpa using ih
    · rw [Step.next_not _ hs]; exact ih

theorem v_pos (α : ℝ) : ∀ j, 1 ≤ (row α j).v
  | 0 => le_rfl
  | 1 => le_rfl
  | n+2 => by
    have ih := v_pos α (n+1)
    change 1 ≤ (row α (n+1)).next.v
    by_cases hs : (row α (n+1)).d < (row α (n+1)).c
    · rw [Step.next_sw _ hs]; exact le_add_left ih
    · rw [Step.next_not _ hs]; exact ih

theorem u_pos (α : ℝ) : ∀ j, 1 ≤ j → 1 ≤ (row α j).u
  | 0 => fun h => absurd h (by norm_num)
  | 1 => fun _ => le_rfl
  | n+2 => fun _ => by
    have hv := v_pos α (n+1)
    change 1 ≤ (row α (n+1)).next.u
    by_cases hs : (row α (n+1)).d < (row α (n+1)).c
    · rw [Step.next_sw _ hs]; exact hv
    · rw [Step.next_not _ hs]; exact le_add_left hv

theorem sg_succ (h : Adm α J) {j : ℕ} (h2 : j < J) :
    (row α (j+1)).σ = open Classical in if (row α j).sw then - (row α j).σ else (row α j).σ := by
  have hd := h.d_pos' h2
  rw [row_succ h.le_half]
  by_cases hs : (row α j).d < (row α j).c
  · rw [Step.next_sw _ hs, ite_eq_left ⟨hd, hs⟩]
  · rw [Step.next_not _ hs, ite_eq_right fun h => hs h.2]

/-- The length recurrence u_{j+1} + ε_j u_{j-1} = (2 - δ_j) u_j. -/
theorem length_rec (h : Adm α J) {j : ℕ} (h1 : 1 ≤ j) (h2 : j < J) :
    ((row α (j+1)).u : ℝ) + (row α j).σ * (row α (j-1)).σ * (row α (j-1)).u =
      (2 - open Classical in if (row α j).sw then 1 else 0) * (row α j).u := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hd := h.d_pos' h2
  have hd0 := h.d_pos' (show i < J by omega)
  have hsq := sg_sq α i
  have e1 : ((row α (i+1+1)).u : ℝ) = (row α (i+1)).v +
      (1 - open Classical in if (row α (i+1)).sw then 1 else 0) * (row α (i+1)).u := by
    rw [row_succ h.le_half (i+1)]
    by_cases hs : (row α (i+1)).d < (row α (i+1)).c
    · rw [Step.next_sw _ hs, ite_eq_left ⟨hd, hs⟩]; simp
    · rw [Step.next_not _ hs, ite_eq_right fun h => hs h.2]; push_cast; ring
  have e2 : (row α (i+1)).σ * (row α i).σ * ((row α i).u : ℝ) =
      (row α (i+1)).u - (row α (i+1)).v := by
    rw [row_succ h.le_half i]
    by_cases hs : (row α i).d < (row α i).c
    · rw [Step.next_sw _ hs]; push_cast; linear_combination (-((row α i).u : ℝ)) * hsq
    · rw [Step.next_not _ hs]; push_cast; linear_combination ((row α i).u : ℝ) * hsq
  rw [e1, e2]; ring

/-! ### Termination -/

/-- The remainders differ from ± (length) α by integers. -/
theorem phase_int (α : ℝ) : ∀ j, (∃ m : ℤ, (row α j).σ * (row α j).A + (row α j).u * α = m) ∧
    ∃ m : ℤ, - (row α j).σ * (row α j).c + (row α j).v * α = m
  | 0 => ⟨⟨1, by simp [row]⟩, ⟨0, by simp [row]⟩⟩
  | 1 => ⟨⟨1, by simp [row, start]⟩, ⟨0, by simp [row, start]⟩⟩
  | n+2 => by
    obtain ⟨⟨m, hm⟩, ⟨k, hk⟩⟩ := phase_int α (n+1)
    change (∃ m : ℤ, (row α (n+1)).next.σ * (row α (n+1)).next.A + (row α (n+1)).next.u * α = m) ∧
      ∃ m : ℤ, - (row α (n+1)).next.σ * (row α (n+1)).next.c + (row α (n+1)).next.v * α = m
    by_cases hs : (row α (n+1)).d < (row α (n+1)).c
    · rw [Step.next_sw _ hs]
      refine ⟨⟨k, hk⟩, ⟨m + k, ?_⟩⟩
      push_cast
      rw [← hm, ← hk]; simp only [Step.d]; ring
    · rw [Step.next_not _ hs]
      refine ⟨⟨m + k, ?_⟩, ⟨k, hk⟩⟩
      push_cast
      rw [← hm, ← hk]; simp only [Step.d]; ring

theorem sg_cases (α : ℝ) (j : ℕ) : (row α j).σ = 1 ∨ (row α j).σ = -1 :=
  mul_self_eq_one_iff.1 (sg_sq α j)

/-- In a complete table α = p/s in lowest terms with s = u + v and last remainder 1/s. -/
theorem Complete.rational (h : Complete α J) :
    (row α J).c = 1 / ((row α J).u + (row α J).v : ℕ) ∧
      ∃ p : ℤ, α = p / ((row α J).u + (row α J).v : ℕ) ∧
        IsCoprime p (((row α J).u + (row α J).v : ℕ) : ℤ) ∧
        ∃ m : ℤ, ((row α J).u : ℤ) * p = - (if (row α J).σ = 1 then 1 else -1) +
          m * ((row α J).u + (row α J).v : ℕ) := by
  have hI := h.inv J le_rfl
  have hA : (row α J).A = (row α J).c := sub_eq_zero.1 h.d_last
  have h1 := hI.det
  rw [hA, ← add_mul] at h1
  have hs : 0 < (((row α J).u + (row α J).v : ℕ) : ℝ) := by
    have := hI.v_pos
    exact_mod_cast (by omega : 0 < (row α J).u + (row α J).v)
  have hc : (row α J).c = 1 / ((row α J).u + (row α J).v : ℕ) := by
    rw [eq_div_iff hs.ne', mul_comm]; push_cast; exact h1
  obtain ⟨⟨m, hm⟩, ⟨k, hk⟩⟩ := phase_int α J
  rw [hA] at hm
  have hp : α * ((row α J).u + (row α J).v : ℕ) = (m + k : ℤ) := by
    push_cast; rw [← hm, ← hk]; ring
  have hp' : α = (m + k : ℤ) / ((row α J).u + (row α J).v : ℕ) := (eq_div_iff hs.ne').2 hp
  have hmul : ((row α J).u : ℝ) * (m + k : ℤ) =
      - (row α J).σ + m * ((row α J).u + (row α J).v : ℕ) := by
    rw [← hp]
    have e1 : (row α J).c * ((row α J).u + (row α J).v : ℕ) = 1 := by
      rw [hc]; field_simp
    linear_combination ((row α J).u + (row α J).v : ℕ) * hm - (row α J).σ * e1
  have hint : ((row α J).u : ℤ) * (m + k) = - (if (row α J).σ = 1 then 1 else -1) +
      m * ((row α J).u + (row α J).v : ℕ) := by
    have e2 : ((if (row α J).σ = 1 then 1 else -1 : ℤ) : ℝ) = (row α J).σ := by
      rcases sg_cases α J with h2 | h2 <;> rw [h2] <;> norm_num
    have : (((row α J).u : ℤ) * (m + k) : ℤ) = (((- (if (row α J).σ = 1 then 1 else -1) +
      m * ((row α J).u + (row α J).v : ℕ)) : ℤ) : ℝ) := by
      rw [Int.cast_add, Int.cast_neg, e2]
      push_cast at hmul ⊢
      exact hmul
    exact_mod_cast this
  refine ⟨hc, m + k, hp', ?_, m, hint⟩
  -- a Bézout relation
  rcases sg_cases α J with h2 | h2
  · rw [ite_eq_left h2] at hint
    exact ⟨-(row α J).u, m, by linear_combination -hint⟩
  · rw [ite_eq_right (by rw [h2]; norm_num)] at hint
    exact ⟨(row α J).u, -m, by linear_combination hint⟩

/-- For rational α the table is complete after finitely many rows. -/
theorem exists_complete (p s : ℕ) (hs : 0 < s) (hα : α = p / s) (h0 : 0 < α) (h : α ≤ 1/2) :
    ∃ J, Complete α J := by
  classical
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  by_contra hne
  -- otherwise all differences are positive
  have hall : ∀ j, 0 < (row α j).d := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | h1
      · exact row_zero_d h
      · have hA : Adm α j := ⟨h0, h, h1, fun i _ hi => ih i hi⟩
        exact lt_of_le_of_ne (hA.inv j le_rfl).d_nonneg fun h2 => hne ⟨j, hA, h2.symm⟩
  have hAdm : ∀ j, 1 ≤ j → Adm α j := fun j hj => ⟨h0, h, hj, fun i _ _ => hall i⟩
  -- the remainders are multiples of 1/s
  have hint : ∀ j, (∃ a : ℕ, (row α j).A * s = a) ∧ ∃ c : ℕ, (row α j).c * s = c := by
    intro j
    induction j with
    | zero =>
      refine ⟨⟨s, one_mul _⟩, ⟨p, ?_⟩⟩
      change α * s = p
      rw [hα]; field_simp
    | succ j ih =>
      obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := ih
      have hd : (row α j).d * s = (a - c : ℤ) := by
        push_cast; rw [Step.d, sub_mul, ha, hc]
      have hd0 : (0:ℤ) ≤ a - c := by
        have : (0:ℝ) ≤ (a - c : ℤ) := by rw [← hd]; exact mul_nonneg (hall j).le hs'.le
        exact_mod_cast this
      obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le hd0
      have hd' : (row α j).d * s = e := by rw [hd, he]; push_cast; rfl
      rw [row_succ h]
      by_cases hsw : (row α j).d < (row α j).c
      · rw [Step.next_sw _ hsw]; exact ⟨⟨c, hc⟩, ⟨e, hd'⟩⟩
      · rw [Step.next_not _ hsw]; exact ⟨⟨e, hd'⟩, ⟨c, hc⟩⟩
  -- the sum of the remainders decreases by at least 1/s
  have hdec : ∀ j : ℕ, ((row α j).A + (row α j).c) * s ≤ (1 + α) * s - j := by
    intro j
    induction j with
    | zero => simp [row]
    | succ j ih =>
      have hI := (hAdm (j+1) (by omega)).inv j (by omega)
      obtain ⟨c, hc⟩ := (hint j).2
      have hc1 : (1:ℝ) ≤ c := by
        have h1 : (0:ℝ) < c := by rw [← hc]; exact mul_pos hI.c_pos hs'
        exact_mod_cast h1
      have e : (row α (j+1)).A + (row α (j+1)).c = (row α j).A := by
        rw [row_succ h, Step.next_A, Step.next_c, max_add_min, Step.d]; ring
      rw [e]
      push_cast
      have : (row α j).A * s = ((row α j).A + (row α j).c) * s - c := by rw [← hc]; ring
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 + α) * s)
  have h1 := hdec n
  have hI := (hAdm (n+1) (by omega)).inv n (by omega)
  have h2 : 0 ≤ ((row α n).A + (row α n).c) * s :=
    mul_nonneg (add_nonneg (hI.c_pos.le.trans hI.c_le) hI.c_pos.le) hs'.le
  linarith

/-! ### The constant solution -/

theorem chi_contDiff : ∀ D : ℕ, ContDiff ℝ ω fun z => chi z D
  | 0 => by
    have : (fun z => chi z 0) = fun _ => 0 := funext chi_zero
    rw [this]; exact contDiff_const
  | 1 => by
    have : (fun z => chi z 1) = fun _ => 1 := funext chi_one
    rw [this]; exact contDiff_const
  | D+2 => by
    have h : (fun z => chi z (D+2)) =
        fun z => 2 * Real.cosh (z/2) * chi z (D+1) - chi z D := funext fun z => chi_rec z D
    rw [h]
    have h1 : ContDiff ℝ ω fun z : ℝ => 2 * Real.cosh (z/2) :=
      contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_id.div_const 2))
    exact (h1.mul (chi_contDiff (D+1))).sub (chi_contDiff D)

/-- χ_{u+v}² - χ_v² = χ_u χ_{u+2v}. -/
theorem chi_sq_sub (z : ℝ) (u v : ℕ) :
    chi z (u+v) ^ 2 - chi z v ^ 2 = chi z u * chi z (u+2*v) := by
  by_cases hz : z = 0
  · subst hz; simp only [chi_zero_field]; push_cast; ring
  · have h1 := sinh_half_ne hz
    unfold chi
    simp only [ite_eq_right hz]
    have e1 : ((u + v : ℕ) : ℝ) * z / 2 = u * z / 2 + v * z / 2 := by push_cast; ring
    have e2 : ((u + 2 * v : ℕ) : ℝ) * z / 2 = u * z / 2 + (v * z / 2 + v * z / 2) := by
      push_cast; ring
    rw [e1, e2, div_pow, div_pow, div_mul_div_comm, ← sq, ← sub_div]
    congr 1
    rw [Real.sinh_add, Real.sinh_add, Real.sinh_add, Real.cosh_add]
    linear_combination (Real.sinh (v*z/2)) ^ 2 * Real.cosh_sq (u*z/2)

/-- χ_u² + χ_v² + 2 cosh(sz/2) χ_u χ_v = χ_s² for s = u + v. -/
theorem chi_terminal (z : ℝ) (u v : ℕ) : chi z u ^ 2 + chi z v ^ 2 +
    2 * Real.cosh (((u + v : ℕ) : ℝ) * z / 2) * chi z u * chi z v = chi z (u+v) ^ 2 := by
  by_cases hz : z = 0
  · subst hz; simp only [chi_zero_field, mul_zero, zero_div, Real.cosh_zero]; push_cast; ring
  · have h1 := sinh_half_ne hz
    unfold chi
    simp only [ite_eq_right hz]
    have e1 : ((u + v : ℕ) : ℝ) * z / 2 = u * z / 2 + v * z / 2 := by push_cast; ring
    rw [e1]
    generalize (u:ℝ) * z / 2 = a
    generalize (v:ℝ) * z / 2 = b
    generalize Real.sinh (z / 2) = w at h1 ⊢
    have key : Real.sinh (a+b) ^ 2 = Real.sinh a ^ 2 + Real.sinh b ^ 2 +
        2 * Real.cosh (a+b) * Real.sinh a * Real.sinh b := by
      rw [Real.sinh_add, Real.cosh_add]
      linear_combination (Real.sinh b ^ 2) * Real.cosh_sq a + (Real.sinh a ^ 2) * Real.cosh_sq b
    rw [div_pow, div_pow, div_pow, key]
    field_simp

namespace Step
variable (z : ℝ) (r : Step)

/-- h⁰ = 2 log(χ_{u+v}/χ_v). -/
def refH : ℝ := 2 * Real.log (chi z (r.u + r.v) / chi z r.v)

/-- l⁰ in an ordinary row: e^{l⁰} = χ_u χ_{u+2v}/χ_v². -/
def refL : ℝ := Real.log (chi z r.u * chi z (r.u + 2*r.v) / chi z r.v ^ 2)

/-- l⁰ in the terminal row: e^{l⁰} = χ_u/χ_v. -/
def refE : ℝ := Real.log (chi z r.u / chi z r.v)

/-- γ = (u+v) z/2. -/
def gam : ℝ := ((r.u + r.v : ℕ) : ℝ) * z / 2

variable {r}

theorem chi_v_pos (hv : 1 ≤ r.v) : 0 < chi z r.v := chi_pos z hv
theorem chi_s_pos (hv : 1 ≤ r.v) : 0 < chi z (r.u + r.v) := chi_pos z (le_add_left hv)
theorem chi_t_pos (hv : 1 ≤ r.v) : 0 < chi z (r.u + 2*r.v) := chi_pos z (by omega)

theorem exp_refH (hv : 1 ≤ r.v) : Real.exp (r.refH z) = chi z (r.u+r.v) ^ 2 / chi z r.v ^ 2 := by
  have h1 := chi_v_pos z hv
  have h2 := chi_s_pos z (r := r) hv
  rw [refH, two_mul, Real.exp_add, Real.exp_log (div_pos h2 h1), div_mul_div_comm, sq, sq]

/-- (plane0): 1 + e^{l⁰} = (χ_D/χ_v)². -/
theorem one_add_exp_refL (hu : 1 ≤ r.u) (hv : 1 ≤ r.v) :
    1 + Real.exp (r.refL z) = (chi z (r.u+r.v) / chi z r.v) ^ 2 := by
  have h1 := chi_v_pos z hv
  have h2 := chi_t_pos z (r := r) hv
  have h3 := chi_pos z hu
  rw [refL, Real.exp_log (by positivity), ← chi_sq_sub, div_pow, sub_div, div_self (by positivity)]
  ring

theorem exp_refE (hu : 1 ≤ r.u) (hv : 1 ≤ r.v) :
    Real.exp (r.refE z) = chi z r.u / chi z r.v :=
  Real.exp_log (div_pos (chi_pos z hu) (chi_v_pos z hv))

theorem refL_eq (hu : 1 ≤ r.u) (hv : 1 ≤ r.v) :
    r.refL z = r.refE z + Real.log (chi z (r.u + 2*r.v) / chi z r.v) := by
  have h1 := chi_v_pos z hv
  have h2 := chi_t_pos z (r := r) hv
  have h3 := chi_pos z hu
  rw [refL, refE, ← Real.log_mul (by positivity) (by positivity), div_mul_div_comm, sq]

/-- The coupling of the constants to the right. -/
theorem refH_next (hv : 1 ≤ r.v) (hd : 0 < r.d) :
    r.next.refH z / 2 + (open Classical in if r.sw then r.refH z / 2 else 0) =
      Real.log (chi z (r.u + 2*r.v) / chi z r.v) := by
  have h1 := chi_v_pos z hv
  have h2 := chi_t_pos z (r := r) hv
  have h3 := chi_s_pos z (r := r) hv
  by_cases hs : r.d < r.c
  · rw [ite_eq_left ⟨hd, hs⟩, next_sw r hs]
    simp only [refH]
    have e : r.v + (r.u + r.v) = r.u + 2 * r.v := by ring
    rw [e, mul_div_cancel_left₀ _ (two_ne_zero), mul_div_cancel_left₀ _ (two_ne_zero),
      ← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  · rw [ite_eq_right fun h => hs h.2, next_not r hs, add_zero]
    simp only [refH]
    have e : r.u + r.v + r.v = r.u + 2 * r.v := by ring
    rw [e, mul_div_cancel_left₀ _ (two_ne_zero)]

/-- The coupling of the constants to the left. -/
theorem refE_next (hv : 1 ≤ r.v) (hσ : r.σ * r.σ = 1) :
    r.next.refE z = r.next.σ * r.σ * (r.refH z / 2) := by
  have h1 := chi_v_pos z hv
  have h3 := chi_s_pos z (r := r) hv
  by_cases hs : r.d < r.c
  · rw [next_sw r hs]
    simp only [refE, refH]
    rw [mul_div_cancel_left₀ _ (two_ne_zero), neg_mul, hσ, neg_one_mul, ← Real.log_inv, inv_div]
  · rw [next_not r hs]
    simp only [refE, refH]
    rw [mul_div_cancel_left₀ _ (two_ne_zero), hσ, one_mul]

end Step

#print axioms Complete.rational
#print axioms exists_complete
#print axioms length_rec
#print axioms Step.refH_next
end XXZ.AnnalsGibbs.TBA.Plane
end
