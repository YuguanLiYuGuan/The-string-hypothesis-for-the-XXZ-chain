import AnnalsGibbs.ClaudeTBAElimA
import AnnalsGibbs.ClaudeTBASrcP

/-!
The fusion relations of the finite chain at rational angles, the closure (4.29), and the rows of the table
(08_easyplane.tex:171-223).

Finitely many pairs of dimensions D_{k_ν} and centres x₀ + iφ_{D_{k_ν}} have complex displacements λ_ν.  `FusionP` collects what
is used about the transfer eigenvalues 𝒯_D(λ; y) and the reduced ones 𝒯̃_D(λ; y) for λ near 0: 𝒯_1 of (3.20), the relations (3.21)
and (4.29) with v = 1, the period 2πi of 𝒯_2, the entire quotients (3.22), the values (3.23) at λ = 0, and the degree of 𝒯_D in
e^{±y/2} with extreme coefficients that do not depend on λ.  05_column.tex:155-158 states the period 2sη = 2πip; the phases of the
rows are used modulo 2π, and the same argument, with the conjugation by diag((-1)^j), gives the period 2πi.

The first part contains the algebra of (3.21) and (4.29).  For entire functions T_D with T_0 = 0, none of them identically zero
for D ≥ 1, the relation (3.21) with v = 1 gives the three-term relation (3.24), the relation (3.21) for all v, and (4.29) for all
v ≤ s from the case v = 1 and the period 2sη of T_1 and T_2.

The second part replaces the compactness argument of 08_easyplane.tex:213-221.  The removed factors and the transfer eigenvalues
have exact orders e^{a|Re y|/2} at both ends, and their changes with the displacements are of lower order.  So a ratio
of the reduced eigenvalues to their values at zero displacement tends to 1 on a closed strip without zeros, with the error
o(1) e^{-|Re y|/2}.

The last part contains the product (4.11) with the phases, the separation of its angles from the closed strips
(08_easyplane.tex:207-214), and the relations (3.21), (4.29) and (3.23) in the rows of the table for the reduced eigenvalues,
after the common factors are cancelled.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Plane

namespace Fus

/-! ### The fusion relations -/

/-- Two entire functions that agree after multiplication by a continuous function with a nonzero value are equal. -/
theorem cancel_ne {f g P : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hP : Continuous P)
    (h0 : ∃ y, P y ≠ 0) (h : ∀ y, f y * P y = g y * P y) (y : ℂ) : f y = g y := by
  obtain ⟨y₀, hy₀⟩ := h0
  refine congrFun (AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := y₀) (fun z _ => hf.analyticAt z)
    (fun z _ => hg.analyticAt z) ?_) y
  filter_upwards [hP.continuousAt.eventually_ne hy₀] with y hy
  exact mul_right_cancel₀ hy (h y)

/-- Entire functions T_D, D ≥ 0, with T_0 = 0, not identically zero for D ≥ 1, that satisfy (3.21) for v = 1. -/
structure Chain1 (η : ℂ) (T : ℕ → ℂ → ℂ) : Prop where
  zero : ∀ y, T 0 y = 0
  diff : ∀ D, Differentiable ℂ (T D)
  ne : ∀ D, 1 ≤ D → ∃ y, T D y ≠ 0
  fus : ∀ D, 1 ≤ D → ∀ y, T D (y + η) * T D (y - η) = T (D+1) y * T (D-1) y + T 1 (y + D * η) * T 1 (y - D * η)

namespace Chain1
variable {η : ℂ} {T : ℕ → ℂ → ℂ} (H : Chain1 η T)
include H

theorem neg : Chain1 (-η) T := by
  refine ⟨H.zero, H.diff, H.ne, fun D hD y => ?_⟩
  have h := H.fus D hD y
  rw [show y + -η = y - η by ring, show y - -η = y + η by ring, show y + D * -η = y - D * η by ring,
    show y - D * -η = y + D * η by ring]
  linear_combination h

theorem ne_shift {D : ℕ} (hD : 1 ≤ D) (b : ℂ) : ∃ y, T D (y + b) ≠ 0 := by
  obtain ⟨y, hy⟩ := H.ne D hD
  exact ⟨y - b, by rwa [sub_add_cancel]⟩

/-- **(3.24)**, the three-term relation, from (3.21) with v = 1. -/
theorem three_term (n : ℕ) : ∀ y, T 1 (y + (n - 1) * η) * T (n+2) y + T 1 (y + (n + 1) * η) * T n (y - 2 * η) =
    T 2 (y + n * η) * T (n+1) (y - η) := by
  induction n with
  | zero => intro y; rw [H.zero]; push_cast; ring_nf
  | succ n ih =>
    have d := H.diff
    intro y
    refine cancel_ne
      (f := fun y => T 1 (y + ((n+1:ℕ) - 1) * η) * T (n+1+2) y + T 1 (y + ((n+1:ℕ) + 1) * η) * T (n+1) (y - 2 * η))
      (g := fun y => T 2 (y + (n+1:ℕ) * η) * T (n+1+1) (y - η)) (P := T (n+1)) ?_ ?_ (d _).continuous
      (H.ne (n+1) (by omega)) (fun y => ?_) y
    · exact (((d 1).comp (differentiable_id.add_const _)).mul (d _)).add
        (((d 1).comp (differentiable_id.add_const _)).mul ((d _).comp (differentiable_id.sub_const _)))
    · exact ((d 2).comp (differentiable_id.add_const _)).mul ((d _).comp (differentiable_id.sub_const _))
    have h1 := H.fus (n+2) (by omega) y
    have h2 := H.fus (n+1) (by omega) (y - η)
    have h3 := ih (y + η)
    rw [show n + 2 - 1 = n + 1 by omega, show n + 2 + 1 = n + 3 by omega] at h1
    rw [show n + 1 - 1 = n by omega, show n + 1 + 1 = n + 2 by omega, show y - η + η = y by ring,
      show y - η - η = y - 2 * η by ring, show y - η + (n+1:ℕ) * η = y + n * η by push_cast; ring,
      show y - η - (n+1:ℕ) * η = y - (n+2:ℕ) * η by push_cast; ring] at h2
    rw [show y + η + (n - 1) * η = y + n * η by ring, show y + η + (n + 1) * η = y + (n+2:ℕ) * η by push_cast; ring,
      show y + η - 2 * η = y - η by ring, show y + η + n * η = y + (n+1:ℕ) * η by push_cast; ring,
      show y + η - η = y by ring] at h3
    rw [show y + ((n+1:ℕ) - 1) * η = y + n * η by push_cast; ring,
      show y + ((n+1:ℕ) + 1) * η = y + (n+2:ℕ) * η by push_cast; ring, show n + 1 + 2 = n + 3 by omega,
      show n + 1 + 1 = n + 2 by omega]
    linear_combination (-T 1 (y + n * η)) * h1 + T 1 (y + (n+2:ℕ) * η) * h2 + T (n+2) (y - η) * h3

/-- F_{ij}(y) = T_{j-i}(y + (i+j)η) for i ≤ j. -/
def FF (T : ℕ → ℂ → ℂ) (η : ℂ) (i j : ℕ) (y : ℂ) : ℂ := T (j - i) (y + ((i:ℂ) + j) * η)

theorem FF_diff (i j : ℕ) : Differentiable ℂ (FF T η i j) := (H.diff _).comp (differentiable_id.add_const _)

theorem FF_self (i : ℕ) (y : ℂ) : FF T η i i y = 0 := by unfold FF; rw [Nat.sub_self, H.zero]

theorem FF_succ_ne (i : ℕ) : ∃ y, FF T η i (i+1) y ≠ 0 := by
  obtain ⟨y, hy⟩ := H.ne_shift le_rfl (((i:ℂ) + (i+1:ℕ)) * η)
  exact ⟨y, by unfold FF; rwa [show i + 1 - i = 1 by omega]⟩

/-- The recursion in the upper index. -/
theorem rec_upper {i n : ℕ} (h : i ≤ n) (y : ℂ) : FF T η n (n+1) y * FF T η i (n+2) y +
    FF T η (n+1) (n+2) y * FF T η i n y = FF T η n (n+2) y * FF T η i (n+1) y := by
  obtain ⟨m, rfl⟩ : ∃ m, n = i + m := ⟨n - i, by omega⟩
  have h1 := H.three_term m (y + ((i:ℂ) + (i+m+2:ℕ)) * η)
  unfold FF
  rw [show i + m + 1 - (i + m) = 1 by omega, show i + m + 2 - i = m + 2 by omega, show i + m + 2 - (i + m + 1) = 1 by omega,
    show i + m - i = m by omega, show i + m + 2 - (i + m) = 2 by omega, show i + m + 1 - i = m + 1 by omega]
  convert h1 using 3 <;> first | (push_cast; ring1) | (congr 1; push_cast; ring1)

/-- The recursion in the lower index. -/
theorem rec_lower {j n : ℕ} (h : n + 2 ≤ j) (y : ℂ) : FF T η n (n+1) y * FF T η (n+2) j y +
    FF T η (n+1) (n+2) y * FF T η n j y = FF T η n (n+2) y * FF T η (n+1) j y := by
  obtain ⟨m, rfl⟩ : ∃ m, j = n + 2 + m := ⟨j - (n+2), by omega⟩
  have h1 := H.neg.three_term m (y + ((n:ℂ) + (n+2+m:ℕ)) * η)
  unfold FF
  rw [show n + 1 - n = 1 by omega, show n + 2 + m - (n + 2) = m by omega, show n + 2 - (n + 1) = 1 by omega,
    show n + 2 + m - n = m + 2 by omega, show n + 2 - n = 2 by omega, show n + 2 + m - (n + 1) = m + 1 by omega, add_comm]
  convert h1 using 3 <;> first | (push_cast; ring1) | (congr 1; push_cast; ring1)

/-- The Plücker relation of four indices, the last two adjacent. -/
theorem plucker_adj {i k : ℕ} (m : ℕ) : ∀ j, j + m = k → i ≤ j → ∀ y, FF T η i k y * FF T η j (k+1) y =
    FF T η i (k+1) y * FF T η j k y + FF T η i j y * FF T η k (k+1) y := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro j hj hi
    rcases m with _ | _ | m
    · obtain rfl : j = k := hj
      intro y; rw [H.FF_self j]; ring
    · subst hj
      intro y
      have h := H.rec_upper hi y
      rw [show j + (0 + 1) + 1 = j + 2 by omega, zero_add]
      linear_combination -h
    · have h1 := ih (m+1) (by omega) (j+1) (by omega) (by omega)
      have h2 := ih m (by omega) (j+2) (by omega) (by omega)
      have d := H.FF_diff
      refine cancel_ne (f := fun y => FF T η i k y * FF T η j (k+1) y)
        (g := fun y => FF T η i (k+1) y * FF T η j k y + FF T η i j y * FF T η k (k+1) y) (P := FF T η (j+1) (j+2))
        ((d _ _).mul (d _ _)) (((d _ _).mul (d _ _)).add ((d _ _).mul (d _ _))) (d _ _).continuous
        (H.FF_succ_ne (j+1)) fun y => ?_
      have r1 := H.rec_lower (j := k+1) (n := j) (by omega) y
      have r2 := H.rec_lower (j := k) (n := j) (by omega) y
      have r3 := H.rec_upper hi y
      linear_combination FF T η i k y * r1 - FF T η i (k+1) y * r2 - FF T η k (k+1) y * r3 +
        FF T η j (j+2) y * h1 y - FF T η j (j+1) y * h2 y

/-- The Plücker relation F_{ik} F_{jl} = F_{il} F_{jk} + F_{ij} F_{kl} for i ≤ j ≤ k ≤ l. -/
theorem plucker_four {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (m : ℕ) : ∀ l, k + m = l → ∀ y,
    FF T η i k y * FF T η j l y = FF T η i l y * FF T η j k y + FF T η i j y * FF T η k l y := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro l hl
    subst hl
    rcases m with _ | _ | m
    · intro y; rw [Nat.add_zero, H.FF_self k]; ring
    · exact H.plucker_adj (k - j) j (by omega) hij
    · have h1 := ih (m+1) (by omega) (k+m+1) (by omega)
      have h2 := ih m (by omega) (k+m) (by omega)
      have d := H.FF_diff
      rw [show k + (m + 1 + 1) = k + m + 2 by omega]
      refine cancel_ne (f := fun y => FF T η i k y * FF T η j (k+m+2) y)
        (g := fun y => FF T η i (k+m+2) y * FF T η j k y + FF T η i j y * FF T η k (k+m+2) y) (P := FF T η (k+m) (k+m+1))
        ((d _ _).mul (d _ _)) (((d _ _).mul (d _ _)).add ((d _ _).mul (d _ _))) (d _ _).continuous
        (H.FF_succ_ne (k+m)) fun y => ?_
      have r1 := H.rec_upper (i := i) (n := k+m) (by omega) y
      have r2 := H.rec_upper (i := j) (n := k+m) (by omega) y
      have r3 := H.rec_upper (i := k) (n := k+m) (by omega) y
      linear_combination FF T η i k y * r2 - FF T η j k y * r1 - FF T η i j y * r3 +
        FF T η (k+m) (k+m+2) y * h1 y - FF T η (k+m+1) (k+m+2) y * h2 y

/-- **(3.21)** for all 0 ≤ v ≤ D from the case v = 1. -/
theorem plucker {D v : ℕ} (h : v ≤ D) (y : ℂ) :
    T D (y + v * η) * T D (y - v * η) = T (D+v) y * T (D-v) y + T v (y + D * η) * T v (y - D * η) := by
  have h1 := H.plucker_four (Nat.zero_le v) h v (D+v) rfl (y - (D + v) * η)
  unfold FF at h1
  rw [Nat.sub_zero, Nat.sub_zero, Nat.sub_zero, show D + v - v = D by omega, show D + v - D = v by omega] at h1
  rw [mul_comm (T D _), mul_comm (T v _)]
  convert h1 using 3 <;> first | (push_cast; ring1) | (congr 1; push_cast; ring1)

/-- **(4.29)** for all v ≤ s from the case v = 1 and the period 2sη of T_1 and T_2. -/
theorem closure {s : ℕ} {κ : ℂ} (p1 : ∀ y, T 1 (y + 2 * s * η) = T 1 y) (p2 : ∀ y, T 2 (y + 2 * s * η) = T 2 y)
    (h1 : ∀ y, T (s+1) y = T (s-1) y + κ * T 1 (y + s * η)) (v : ℕ) :
    v ≤ s → ∀ y, T (s+v) y = T (s-v) y + κ * T v (y + s * η) := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv
    rcases v with _ | _ | v
    · intro y; rw [H.zero, Nat.sub_zero, Nat.add_zero, mul_zero, add_zero]
    · exact h1
    · have a1 := ih (v+1) (by omega) (by omega)
      have a2 := ih v (by omega) (by omega)
      have d := H.diff
      obtain ⟨n, rfl⟩ : ∃ n, s = n + (v + 2) := ⟨s - (v+2), by omega⟩
      rw [show n + (v + 2) - (v + 1 + 1) = n by omega]
      rw [show n + (v + 2) - (v + 1) = n + 1 by omega] at a1
      rw [show n + (v + 2) - v = n + 2 by omega] at a2
      intro y
      set S : ℂ := ((n + (v + 2) : ℕ) : ℂ) with hS
      refine cancel_ne (f := T (n + (v+2) + (v+1+1))) (g := fun y => T n y + κ * T (v+1+1) (y + S * η))
        (P := fun y => T 1 (y + (S + v - 1) * η)) (d _)
        ((d _).add (((d _).comp (differentiable_id.add_const _)).const_mul _)) ((d 1).continuous.comp (by fun_prop))
        (H.ne_shift le_rfl _) (fun y => ?_) y
      have b1 := H.three_term (n + (v+2) + v) y
      have b2 := H.neg.three_term n (y - 2 * η)
      have b3 := H.three_term v (y + S * η)
      have c1 := a1 (y - η)
      have c2 := a2 (y - 2 * η)
      have q1 := p1 (y - 2 * η + (n - 1) * -η)
      have q2 := p1 (y - 2 * η + (n + 1) * -η)
      have q3 := p2 (y - 2 * η + n * -η)
      rw [show y - 2 * η + (n - 1) * -η + 2 * S * η = y + (S + v + 1) * η by rw [hS]; push_cast; ring] at q1
      rw [show y - 2 * η + (n + 1) * -η + 2 * S * η = y + (S + v - 1) * η by rw [hS]; push_cast; ring] at q2
      rw [show y - 2 * η + n * -η + 2 * S * η = y + (S + v) * η by rw [hS]; push_cast; ring] at q3
      rw [← q1, ← q2, ← q3, show y - 2 * η - 2 * -η = y by ring, show y - 2 * η - -η = y - η by ring] at b2
      rw [show y + ((n + (v+2) + v : ℕ) - 1) * η = y + (S + v - 1) * η by rw [hS]; push_cast; ring,
        show y + ((n + (v+2) + v : ℕ) + 1) * η = y + (S + v + 1) * η by rw [hS]; push_cast; ring,
        show y + ((n + (v+2) + v : ℕ):ℂ) * η = y + (S + v) * η by rw [hS]; push_cast; ring] at b1
      rw [show y + S * η + (v - 1) * η = y + (S + v - 1) * η by ring, show y + S * η + (v + 1) * η = y + (S + v + 1) * η by ring,
        show y + S * η + v * η = y + (S + v) * η by ring, show y + S * η - 2 * η = y - 2 * η + S * η by ring,
        show y + S * η - η = y - η + S * η by ring] at b3
      rw [show n + (v + 2) + (v + 1 + 1) = n + (v+2) + v + 2 by omega, show v + 1 + 1 = v + 2 by omega]
      rw [show n + (v + 2) + (v + 1) = n + (v+2) + v + 1 by omega] at c1
      linear_combination b1 - b2 - κ * b3 - T 1 (y + (S + v + 1) * η) * c2 + T 2 (y + (S + v) * η) * c1

/-- A period of T_1 and T_2 is a period of every T_D. -/
theorem period {P : ℂ} (p1 : ∀ y, T 1 (y + P) = T 1 y) (p2 : ∀ y, T 2 (y + P) = T 2 y) (D : ℕ) : ∀ y, T D (y + P) = T D y := by
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    rcases D with _ | _ | _ | D
    · intro y; rw [H.zero, H.zero]
    · exact p1
    · exact p2
    · have a1 := ih (D+1) (by omega)
      have a2 := ih (D+2) (by omega)
      refine cancel_ne (f := fun y => T (D+3) (y + P)) (P := T (D+1)) ((H.diff _).comp (differentiable_id.add_const _)) (H.diff _)
        (H.diff _).continuous (H.ne (D+1) (by omega)) fun y => ?_
      have h1 := H.fus (D+2) (by omega) y
      have h2 := H.fus (D+2) (by omega) (y + P)
      rw [show y + P + η = y + η + P by ring, show y + P - η = y - η + P by ring, a2, a2,
        show y + P + (D+2:ℕ) * η = y + (D+2:ℕ) * η + P by ring, show y + P - (D+2:ℕ) * η = y - (D+2:ℕ) * η + P by ring, p1, p1,
        show D + 2 - 1 = D + 1 by omega, a1] at h2
      rw [show D + 2 - 1 = D + 1 by omega] at h1
      linear_combination h1 - h2

end Chain1

/-! ### Growth at both ends of a strip -/

/-- The weight e^{a|Re y|/2}. -/
def wt (a : ℝ) (y : ℂ) : ℝ := Real.exp (a * (|y.re| / 2))

theorem wt_pos (a : ℝ) (y : ℂ) : 0 < wt a y := Real.exp_pos _

theorem wt_add (a b : ℝ) (y : ℂ) : wt (a + b) y = wt a y * wt b y := by unfold wt; rw [add_mul, Real.exp_add]

theorem wt_zero (y : ℂ) : wt 0 y = 1 := by unfold wt; rw [zero_mul, Real.exp_zero]

theorem wt_mono {a b : ℝ} (h : a ≤ b) (y : ℂ) : wt a y ≤ wt b y :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h (by positivity))

theorem wt_one (y : ℂ) : 1 ≤ wt 1 y := (wt_zero y).symm.le.trans (wt_mono zero_le_one y)

variable {Λ : Type*} {l : Filter Λ} {a b : ℝ}

/-- F_0 is of order e^{a|Re y|/2}, and F_λ - F_0 is o(1) e^{(a-1)|Re y|/2} uniformly in y. -/
structure Ord (l : Filter Λ) (a : ℝ) (F0 : ℂ → ℂ) (F : Λ → ℂ → ℂ) : Prop where
  bdd : ∃ C, 0 ≤ C ∧ ∀ y, ‖F0 y‖ ≤ C * wt a y
  near : ∀ ε > 0, ∀ᶠ lam in l, ∀ y, ‖F lam y - F0 y‖ ≤ ε * wt (a - 1) y

theorem Ord.mul {F0 G0 : ℂ → ℂ} {F G : Λ → ℂ → ℂ} (h : Ord l a F0 F) (h' : Ord l b G0 G) :
    Ord l (a + b) (fun y => F0 y * G0 y) (fun lam y => F lam y * G lam y) := by
  obtain ⟨C, hC, h1⟩ := h.bdd
  obtain ⟨C', hC', h2⟩ := h'.bdd
  refine ⟨⟨C * C', by positivity, fun y => ?_⟩, fun ε hε => ?_⟩
  · rw [norm_mul, wt_add]
    calc _ ≤ (C * wt a y) * (C' * wt b y) :=
          mul_le_mul (h1 y) (h2 y) (norm_nonneg _) (mul_nonneg hC (wt_pos a y).le)
      _ = _ := by ring
  · obtain ⟨δ, hδ, h3, h4⟩ : ∃ δ > 0, δ ≤ 1 ∧ δ * (C' + 1 + C) ≤ ε := by
      refine ⟨min 1 (ε / (C' + 1 + C)), by positivity, min_le_left _ _, ?_⟩
      calc _ ≤ ε / (C' + 1 + C) * (C' + 1 + C) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = ε := by field_simp
    filter_upwards [h.near δ hδ, h'.near δ hδ] with lam e1 e2 y
    have p1 := wt_pos (a - 1) y
    have p2 := wt_pos b y
    have w1 : wt (a - 1) y * wt b y = wt (a + b - 1) y := by rw [← wt_add]; congr 1; ring
    have w2 : wt a y * wt (b - 1) y = wt (a + b - 1) y := by rw [← wt_add]; congr 1; ring
    have w3 : wt (a - 1) y * wt (b - 1) y ≤ wt (a + b - 1) y := by
      rw [← w1]; exact mul_le_mul_of_nonneg_left (wt_mono (by linarith) y) p1.le
    have e : F lam y * G lam y - F0 y * G0 y =
        (F lam y - F0 y) * (G lam y - G0 y) + (F lam y - F0 y) * G0 y + F0 y * (G lam y - G0 y) := by ring
    rw [e]
    refine (norm_add₃_le).trans ?_
    rw [norm_mul, norm_mul, norm_mul]
    have t1 : ‖F lam y - F0 y‖ * ‖G lam y - G0 y‖ ≤ δ * wt (a + b - 1) y := by
      calc _ ≤ (δ * wt (a-1) y) * (δ * wt (b-1) y) := mul_le_mul (e1 y) (e2 y) (norm_nonneg _) (by positivity)
        _ = δ * δ * (wt (a-1) y * wt (b-1) y) := by ring
        _ ≤ δ * 1 * wt (a + b - 1) y := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h3 hδ.le) w3 (mul_pos p1 (wt_pos _ _)).le (by positivity)
        _ = _ := by ring
    have t2 : ‖F lam y - F0 y‖ * ‖G0 y‖ ≤ δ * C' * wt (a + b - 1) y := by
      calc _ ≤ (δ * wt (a-1) y) * (C' * wt b y) := mul_le_mul (e1 y) (h2 y) (norm_nonneg _) (by positivity)
        _ = _ := by rw [← w1]; ring
    have t3 : ‖F0 y‖ * ‖G lam y - G0 y‖ ≤ δ * C * wt (a + b - 1) y := by
      calc _ ≤ (C * wt a y) * (δ * wt (b-1) y) :=
            mul_le_mul (h1 y) (e2 y) (norm_nonneg _) (mul_nonneg hC (wt_pos _ _).le)
        _ = _ := by rw [← w2]; ring
    calc _ ≤ δ * (C' + 1 + C) * wt (a + b - 1) y := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (wt_pos _ _).le

theorem Ord.one : Ord l 0 (fun _ => 1) (fun _ _ => 1) :=
  ⟨⟨1, zero_le_one, fun y => by rw [wt_zero, norm_one, mul_one]⟩, fun ε hε => Eventually.of_forall fun lam y => by
    rw [sub_self, norm_zero]; exact (mul_pos hε (wt_pos _ _)).le⟩

theorem Ord.prod {κ : Type*} (s : Finset κ) {a : κ → ℝ} {F0 : κ → ℂ → ℂ} {F : κ → Λ → ℂ → ℂ}
    (h : ∀ i ∈ s, Ord l (a i) (F0 i) (F i)) :
    Ord l (∑ i ∈ s, a i) (fun y => ∏ i ∈ s, F0 i y) (fun lam y => ∏ i ∈ s, F i lam y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Ord.one
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Ord.comp {Λ' : Type*} {l' : Filter Λ'} {m : Λ' → Λ} (hm : Tendsto m l' l) {F0 : ℂ → ℂ} {F : Λ → ℂ → ℂ}
    (h : Ord l a F0 F) : Ord l' a F0 (fun lam => F (m lam)) := ⟨h.bdd, fun ε hε => hm.eventually (h.near ε hε)⟩

/-- f has at least the order e^{a|Re y|/2} for large |Re y|. -/
def Low (a : ℝ) (f : ℂ → ℂ) : Prop := ∃ c > 0, ∃ X : ℝ, ∀ y : ℂ, X ≤ |y.re| → c * wt a y ≤ ‖f y‖

theorem Low.mul {f g : ℂ → ℂ} (h : Low a f) (h' : Low b g) : Low (a + b) fun y => f y * g y := by
  obtain ⟨c, hc, X, h1⟩ := h
  obtain ⟨c', hc', X', h2⟩ := h'
  refine ⟨c * c', mul_pos hc hc', max X X', fun y hy => ?_⟩
  rw [norm_mul, wt_add]
  calc c * c' * (wt a y * wt b y) = (c * wt a y) * (c' * wt b y) := by ring
    _ ≤ _ := mul_le_mul (h1 y ((le_max_left _ _).trans hy)) (h2 y ((le_max_right _ _).trans hy))
      (mul_pos hc' (wt_pos _ _)).le (norm_nonneg _)

theorem Low.const {c : ℂ} (hc : c ≠ 0) : Low 0 fun _ => c :=
  ⟨‖c‖, norm_pos_iff.2 hc, 0, fun y _ => by rw [wt_zero, mul_one]⟩

theorem Low.prod {κ : Type*} (s : Finset κ) {a : κ → ℝ} {f : κ → ℂ → ℂ} (h : ∀ i ∈ s, Low (a i) (f i)) :
    Low (∑ i ∈ s, a i) fun y => ∏ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Low.const one_ne_zero
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Low.ne {f : ℂ → ℂ} (h : Low a f) : ∃ y, f y ≠ 0 := by
  obtain ⟨c, hc, X, h1⟩ := h
  refine ⟨((max X 0 : ℝ) : ℂ), fun h2 => ?_⟩
  have h3 := h1 ((max X 0 : ℝ) : ℂ) (by rw [Complex.ofReal_re, abs_of_nonneg (le_max_right _ _)]; exact le_max_left _ _)
  rw [h2, norm_zero] at h3
  exact absurd h3 (not_le.2 (mul_pos hc (wt_pos _ _)))

/-- A function that differs from one of order e^{a|Re y|/2} by a lower order has this order. -/
theorem Low.of_near {f g : ℂ → ℂ} (h : Low a f) {C : ℝ} (hg : ∀ y, ‖g y - f y‖ ≤ C * wt (a - 1) y) : Low a g := by
  obtain ⟨c, hc, X, h1⟩ := h
  refine ⟨c/2, half_pos hc, max X (2 * (2 * |C| / c)), fun y hy => ?_⟩
  have h2 := h1 y ((le_max_left _ _).trans hy)
  have h3 := (le_max_right _ _).trans hy
  have h4 : 2 * |C| / c ≤ wt 1 y := by
    unfold wt
    have := Real.add_one_le_exp (1 * (|y.re|/2))
    linarith
  rw [div_le_iff₀ hc] at h4
  have h5 : wt a y = wt (a - 1) y * wt 1 y := by rw [← wt_add]; congr 1; ring
  have h6 : C * wt (a-1) y ≤ c / 2 * wt a y := by
    rw [h5]
    have := mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith : |C| ≤ c/2 * wt 1 y)) (wt_pos (a-1) y).le
    linarith
  have h7 := norm_sub_norm_le (f y) (g y)
  rw [norm_sub_rev] at h7
  linarith [hg y]

/-! ### The function φ -/

theorem sinh_le (z : ℂ) : ‖Complex.sinh z‖ ≤ Real.exp |z.re| := by
  unfold Complex.sinh
  rw [norm_div, Complex.norm_two]
  have h := norm_sub_le (Complex.exp z) (Complex.exp (-z))
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at h
  have h1 := Real.exp_le_exp.2 (le_abs_self z.re)
  have h2 := Real.exp_le_exp.2 (neg_le_abs z.re)
  linarith

theorem phi_upper (a y : ℂ) : ‖Raw.phiH (a - y)‖ ≤ Real.exp (|a.re| / 2) * wt 1 y := by
  unfold Raw.phiH wt
  rw [← Real.exp_add]
  refine (sinh_le _).trans (Real.exp_le_exp.2 ?_)
  have e : ((a - y)/2).re = (a.re - y.re)/2 := by simp
  rw [e, abs_div, abs_two]
  linarith [abs_sub a.re y.re]

theorem phi_low (a : ℂ) : Low 1 fun y => Raw.phiH (a - y) := by
  refine ⟨Real.exp (-(|a.re|/2)) / 4, by positivity, |a.re| + 2, fun y hy => ?_⟩
  unfold Raw.phiH wt
  have e : ((a - y)/2).re = (a.re - y.re)/2 := by simp
  have h1 := sinh_norm_ge ((a - y)/2).re ((a - y)/2).im
  rw [Complex.re_add_im, e, Real.abs_sinh, abs_div, abs_two] at h1
  refine le_trans ?_ h1
  have h2 : |y.re| - |a.re| ≤ |a.re - y.re| := by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
  set u := |a.re - y.re| / 2 with hu
  have h3 : 1 ≤ u := by linarith
  have h4 := Real.add_one_le_exp u
  have h5 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h6 : Real.exp (-(|a.re|/2)) * Real.exp (1 * (|y.re|/2)) ≤ Real.exp u := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  rw [Real.sinh_eq]
  linarith

/-- For two arguments with a fixed difference the opposite displacements ±μ change φφ by a constant. -/
theorem phi_pair (w w' μ : ℂ) : Raw.phiH (w + μ) * Raw.phiH (w' - μ) = Raw.phiH w * Raw.phiH w' +
    (Complex.cosh ((w - w')/2) - Complex.cosh ((w - w')/2 + μ)) / 2 := by
  have h : ∀ a b : ℂ, Complex.sinh a * Complex.sinh b = (Complex.cosh (a + b) - Complex.cosh (a - b)) / 2 := fun a b => by
    rw [Complex.cosh_add, Complex.cosh_sub]; ring
  unfold Raw.phiH
  rw [h, h, show (w + μ)/2 + (w' - μ)/2 = w/2 + w'/2 by ring, show (w + μ)/2 - (w' - μ)/2 = (w - w')/2 + μ by ring,
    show w/2 - w'/2 = (w - w')/2 by ring]
  ring

/-- The change of φ(w + η)φ(w - η) under the displacement λ of a pair. -/
def shiftC (η lam : ℂ) : ℂ := (Complex.cosh η - Complex.cosh (η + lam/2)) / 2

theorem shiftC_zero (η : ℂ) : shiftC η 0 = 0 := by unfold shiftC; rw [zero_div, add_zero, sub_self, zero_div]

theorem shiftC_tendsto (η : ℂ) : Tendsto (shiftC η) (𝓝 0) (𝓝 0) := by
  have h : Continuous (shiftC η) := by unfold shiftC; fun_prop
  exact h.tendsto' 0 0 (shiftC_zero η)

theorem phi_shift (η w lam : ℂ) : Raw.phiH (w + (η + lam/2)) * Raw.phiH (w - (η + lam/2)) =
    Raw.phiH (w + η) * Raw.phiH (w - η) + shiftC η lam := by
  have h := phi_pair (w + η) (w - η) (lam/2)
  rw [show w + η - (w - η) = 2 * η by ring, mul_div_cancel_left₀ _ (two_ne_zero' ℂ)] at h
  rw [show w + (η + lam/2) = w + η + lam/2 by ring, show w - (η + lam/2) = w - η - lam/2 by ring, h]
  rfl

open Column

theorem rem_prod (η : ℂ) (d D : ℕ) (w lam : ℂ) : Column.rem Raw.phiH η d D w lam = ∏ i ∈ Finset.range (d - D),
    (Raw.phiH (w + (((d - D : ℕ):ℂ) - 1 - 2 * (i:ℂ)) * η + η) * Raw.phiH (w + (((d - D : ℕ):ℂ) - 1 - 2 * (i:ℂ)) * η - η) +
      shiftC η lam) := by
  unfold Column.rem two Qs
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← phi_shift]
  congr 2 <;> ring

/-- The factors removed from one pair in (3.22): the order in y, and uniform convergence as λ → 0. -/
theorem rem_ord (η a : ℂ) (d D : ℕ) : Ord (𝓝 (0:ℂ)) (2 * (d - D : ℕ)) (fun y => Column.rem Raw.phiH η d D (a - y) 0)
    fun lam y => Column.rem Raw.phiH η d D (a - y) lam := by
  have h : ∀ c : ℂ, Ord (𝓝 (0:ℂ)) 2 (fun y => Raw.phiH (a - y + c + η) * Raw.phiH (a - y + c - η) + shiftC η 0)
      fun lam y => Raw.phiH (a - y + c + η) * Raw.phiH (a - y + c - η) + shiftC η lam := by
    intro c
    constructor
    · refine ⟨Real.exp (|(a+c+η).re|/2) * Real.exp (|(a+c-η).re|/2), by positivity, fun y => ?_⟩
      rw [shiftC_zero, add_zero, norm_mul, show a - y + c + η = a + c + η - y by ring, show a - y + c - η = a + c - η - y by ring]
      calc _ ≤ (Real.exp (|(a+c+η).re|/2) * wt 1 y) * (Real.exp (|(a+c-η).re|/2) * wt 1 y) :=
            mul_le_mul (phi_upper _ _) (phi_upper _ _) (norm_nonneg _) (mul_pos (Real.exp_pos _) (wt_pos _ _)).le
        _ = _ := by rw [show (2:ℝ) = 1 + 1 by norm_num, wt_add]; ring
    · intro ε hε
      have h1 := (shiftC_tendsto η).eventually (Metric.ball_mem_nhds (0:ℂ) hε)
      filter_upwards [h1] with lam h2 y
      rw [shiftC_zero, add_zero, add_sub_cancel_left]
      rw [dist_zero_right] at h2
      have h3 := wt_one y
      rw [show (2:ℝ) - 1 = 1 by norm_num]
      nlinarith
  have h1 := Ord.prod (Finset.range (d - D)) fun i _ => h ((((d - D : ℕ):ℂ) - 1 - 2 * (i:ℂ)) * η)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm] at h1
  simp only [rem_prod]
  exact h1

theorem Qs_low (η a : ℂ) (n : ℕ) : Low n fun y => Qs Raw.phiH η n (a - y) := by
  have h := Low.prod (Finset.range n) (a := fun _ => 1)
    (f := fun i y => Raw.phiH (a + ((n:ℂ) - 1 - 2 * (i:ℂ)) * η - y)) fun i _ => phi_low _
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
  refine Eq.mp (congrArg (Low n) (funext fun y => ?_)) h
  unfold Qs
  exact Finset.prod_congr rfl fun i _ => by
    rw [show a + ((n:ℂ) - 1 - 2 * (i:ℂ)) * η - y = a - y + ((n:ℂ) - 1 - 2 * (i:ℂ)) * η by ring]

theorem rem_low (η a lam : ℂ) (d D : ℕ) : Low (2 * (d - D : ℕ)) fun y => Column.rem Raw.phiH η d D (a - y) lam := by
  have h := (Qs_low η (a + (η + lam/2)) (d - D)).mul (Qs_low η (a - (η + lam/2)) (d - D))
  rw [← two_mul] at h
  refine Eq.mp (congrArg (Low _) (funext fun y => ?_)) h
  unfold Column.rem two
  rw [show a + (η + lam/2) - y = a - y + (η + lam/2) by ring, show a - (η + lam/2) - y = a - y - (η + lam/2) by ring]

/-! ### Quotients of entire functions -/

theorem punct_ne {P : ℂ → ℂ} (hP : Differentiable ℂ P) (h0 : ∃ y, P y ≠ 0) (x : ℂ) : ∀ᶠ y in 𝓝[≠] x, P y ≠ 0 := by
  rcases (hP.analyticAt x).eventually_eq_zero_or_eventually_ne_zero with h | h
  · obtain ⟨y, hy⟩ := h0
    exact absurd (congrFun (AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := x) (fun z _ => hP.analyticAt z)
      (fun z _ => analyticAt_const (v := (0:ℂ))) h) y) hy
  · exact h

theorem compact_eventually {p : Λ → ℂ → Prop} {K : Set ℂ} (hK : IsCompact K)
    (h : ∀ z ∈ K, ∃ t ∈ 𝓝 z, ∀ᶠ lam in l, ∀ y ∈ t, p lam y) : ∀ᶠ lam in l, ∀ y ∈ K, p lam y := by
  refine hK.induction_on (p := fun s => ∀ᶠ lam in l, ∀ y ∈ s, p lam y) (Eventually.of_forall fun lam y hy => hy.elim)
    (fun s t hst h => h.mono fun lam h y hy => h y (hst hy)) (fun s t h1 h2 => ?_) fun z hz => ?_
  · filter_upwards [h1, h2] with lam a b y hy
    exact hy.elim (a y) (b y)
  · obtain ⟨t, ht, h1⟩ := h z hz
    exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, h1⟩

/-- If f_λ P_λ = S_λ with f_λ entire, and P_λ → P_0, S_λ → S_0 uniformly on compact sets with P_0 not identically zero, then
f_λ → f_0 uniformly on compact sets: on a circle around each point where P_0 has no zero the quotients converge, and the
maximum principle gives the disc. -/
theorem quot_uniform {f P S : Λ → ℂ → ℂ} {f0 P0 S0 : ℂ → ℂ} (hf : ∀ᶠ lam in l, Differentiable ℂ (f lam))
    (hf0 : Differentiable ℂ f0) (hP0 : Differentiable ℂ P0) (h0 : ∃ y, P0 y ≠ 0) (e0 : ∀ y, f0 y * P0 y = S0 y)
    (e : ∀ᶠ lam in l, ∀ y, f lam y * P lam y = S lam y)
    (hP : ∀ K, IsCompact K → ∀ ε > 0, ∀ᶠ lam in l, ∀ y ∈ K, ‖P lam y - P0 y‖ ≤ ε)
    (hS : ∀ K, IsCompact K → ∀ ε > 0, ∀ᶠ lam in l, ∀ y ∈ K, ‖S lam y - S0 y‖ ≤ ε)
    {K : Set ℂ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ lam in l, ∀ y ∈ K, ‖f lam y - f0 y‖ ≤ ε := by
  refine compact_eventually hK fun z _ => ?_
  obtain ⟨ρ, hρ, h1⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 (punct_ne hP0 h0 z))
  have hr : 0 < ρ/2 := half_pos hρ
  have hs := isCompact_sphere z (ρ/2)
  obtain ⟨m, hm, h2⟩ := hs.exists_forall_le' (f := fun y => ‖P0 y‖) (a := 0) hP0.continuous.norm.continuousOn fun y hy => by
    refine norm_pos_iff.2 (h1 y ?_ ?_)
    · rw [Metric.mem_sphere] at hy; rw [Metric.mem_ball, hy]; linarith
    · rintro rfl; rw [Metric.mem_sphere, dist_self] at hy; linarith
  obtain ⟨M, h3⟩ := hs.exists_bound_of_continuousOn hf0.continuous.continuousOn
  have hM : 0 ≤ |M| := abs_nonneg M
  obtain ⟨δ, hδ, d1, d2⟩ : ∃ δ > 0, δ ≤ m/2 ∧ δ * (1 + |M|) ≤ ε * (m/2) := by
    refine ⟨min (m/2) (ε * (m/2) / (1 + |M|)), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ ε * (m/2) / (1 + |M|) * (1 + |M|) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = _ := by field_simp
  refine ⟨Metric.closedBall z (ρ/2), Metric.closedBall_mem_nhds z hr, ?_⟩
  filter_upwards [hf, e, hP _ hs δ hδ, hS _ hs δ hδ] with lam g1 g2 g3 g4 y hy
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun y => f lam y - f0 y) Metric.isBounded_ball
    (g1.sub hf0).diffContOnCl (fun w hw => ?_) (by rwa [closure_ball z hr.ne'])
  rw [frontier_ball z hr.ne'] at hw
  have k1 := h2 w hw
  have k2 := h3 w hw
  have k3 := g3 w hw
  have k4 := g4 w hw
  have k5 : m/2 ≤ ‖P lam w‖ := by
    have := norm_sub_norm_le (P0 w) (P lam w)
    rw [norm_sub_rev] at this
    linarith
  have k6 : (f lam w - f0 w) * P lam w = (S lam w - S0 w) - f0 w * (P lam w - P0 w) := by
    rw [← g2 w, ← e0 w]; ring
  have k7 : ‖f lam w - f0 w‖ * ‖P lam w‖ ≤ δ * (1 + |M|) := by
    rw [← norm_mul, k6]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have := mul_le_mul (k2.trans (le_abs_self M)) k3 (norm_nonneg _) hM
    linarith
  have k8 : ‖f lam w - f0 w‖ * (m/2) ≤ ε * (m/2) :=
    (mul_le_mul_of_nonneg_left k5 (norm_nonneg _)).trans (k7.trans d2)
  exact le_of_mul_le_mul_right k8 (by positivity)

theorem Ord.compact {F0 : ℂ → ℂ} {F : Λ → ℂ → ℂ} (h : Ord l a F0 F) (K : Set ℂ) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ lam in l, ∀ y ∈ K, ‖F lam y - F0 y‖ ≤ ε := by
  have hc : Continuous (wt (a - 1)) := by unfold wt; fun_prop
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  filter_upwards [h.near (ε / (|M| + 1)) (by positivity)] with lam h1 y hy
  refine (h1 y).trans ?_
  have h2 := (le_abs_self _).trans ((hM y hy).trans (le_abs_self M))
  have h3 : ε / (|M| + 1) * wt (a-1) y ≤ ε / (|M| + 1) * (|M| + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact h3.trans (by field_simp; exact le_rfl)

/-- **The closed strips** (08_easyplane.tex:213-221).  Let f_λ P_λ = S_λ with f_λ entire, where S_0 and P_0 have exact orders and
the changes with λ are of lower order.  If f_0 has no zero in a closed set A of bounded height, then f_λ/f_0 - 1 is
o(1) e^{-|Re y|/2} uniformly on A. -/
theorem ratio_small {n q : ℝ} {f S P : Λ → ℂ → ℂ} {f0 S0 P0 : ℂ → ℂ} (hf : ∀ᶠ lam in l, Differentiable ℂ (f lam))
    (hf0 : Differentiable ℂ f0) (hP0 : Differentiable ℂ P0) (hS : Ord l n S0 S) (hSl : Low n S0) (hP : Ord l q P0 P)
    (hPl : Low q P0) (e0 : ∀ y, f0 y * P0 y = S0 y) (e : ∀ᶠ lam in l, ∀ y, f lam y * P lam y = S lam y)
    {A : Set ℂ} (hA : IsClosed A) {Y : ℝ} (hY : ∀ y ∈ A, |y.im| ≤ Y) (hne : ∀ y ∈ A, f0 y ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ lam in l, ∀ y ∈ A, ‖f lam y / f0 y - 1‖ ≤ ε * wt (-1) y := by
  obtain ⟨C1, hC1, u1⟩ := hS.bdd
  obtain ⟨C2, hC2, u2⟩ := hP.bdd
  obtain ⟨c1, hc1, X1, v1⟩ := hSl
  obtain ⟨c2, hc2, X2, v2⟩ := hPl
  set X := max X1 X2 with hX
  -- the compact part
  have hK : IsCompact (A ∩ {y : ℂ | |y.re| ≤ X}) := by
    refine Metric.isCompact_of_isClosed_isBounded (hA.inter (isClosed_le (by fun_prop) continuous_const)) ?_
    refine (Metric.isBounded_closedBall (x := (0:ℂ)) (r := |X| + |Y|)).subset fun y hy => ?_
    rw [mem_closedBall_zero_iff]
    exact (Complex.norm_le_abs_re_add_abs_im y).trans
      (add_le_add (hy.2.trans (le_abs_self X)) ((hY y hy.1).trans (le_abs_self Y)))
  obtain ⟨m, hm, hm'⟩ := hK.exists_forall_le' (f := fun y => ‖f0 y‖) (a := 0) hf0.continuous.norm.continuousOn fun y hy =>
    norm_pos_iff.2 (hne y hy.1)
  have mid := quot_uniform hf hf0 hP0 (Low.ne ⟨c2, hc2, X2, v2⟩) e0 e hP.compact hS.compact hK
    (ε := ε * Real.exp (-(|X|/2)) * m) (by positivity)
  -- the ends
  obtain ⟨δ, hδ, d1, d2⟩ : ∃ δ > 0, δ ≤ c2/2 ∧ δ * (C2 + C1 + 1) ≤ ε * (c2/2 * c1) := by
    refine ⟨min (c2/2) (ε * (c2/2 * c1) / (C2 + C1 + 1)), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ ε * (c2/2 * c1) / (C2 + C1 + 1) * (C2 + C1 + 1) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = _ := by field_simp
  filter_upwards [mid, e, hS.near δ hδ, hP.near δ hδ] with lam g1 g2 g3 g4 y hy
  have f1 := hne y hy
  have hw := wt_pos (-1) y
  rcases le_or_gt (|y.re|) X with h | h
  · have k1 := g1 y ⟨hy, h⟩
    have k2 := hm' y ⟨hy, h⟩
    rw [div_sub_one f1, norm_div, div_le_iff₀ (norm_pos_iff.2 f1)]
    have k3 : Real.exp (-(|X|/2)) ≤ wt (-1) y := by
      unfold wt
      exact Real.exp_le_exp.2 (by linarith [le_abs_self X])
    calc _ ≤ ε * Real.exp (-(|X|/2)) * m := k1
      _ ≤ ε * wt (-1) y * ‖f0 y‖ := mul_le_mul (mul_le_mul_of_nonneg_left k3 hε.le) k2 hm.le (by positivity)
  · have a1 := v1 y ((le_max_left _ _).trans h.le)
    have a2 := v2 y ((le_max_right _ _).trans h.le)
    have w1 := wt_pos n y
    have w2 := wt_pos q y
    have w3 : wt (n - 1) y = wt n y * wt (-1) y := by rw [← wt_add]; congr 1
    have w4 : wt (q - 1) y = wt q y * wt (-1) y := by rw [← wt_add]; congr 1
    have w5 : wt (-1) y ≤ 1 := (wt_mono (by norm_num) y).trans (wt_zero y).le
    have b1 := g3 y
    have b2 := g4 y
    have a3 : c2/2 * wt q y ≤ ‖P lam y‖ := by
      have := norm_sub_norm_le (P0 y) (P lam y)
      rw [norm_sub_rev] at this
      have h1 : δ * wt (q-1) y ≤ c2/2 * wt q y := by
        rw [w4]
        calc δ * (wt q y * wt (-1) y) ≤ (c2/2) * (wt q y * 1) :=
              mul_le_mul d1 (mul_le_mul_of_nonneg_left w5 w2.le) (by positivity) (by positivity)
          _ = _ := by ring
      linarith
    have n1 : P lam y ≠ 0 := norm_pos_iff.1 ((by positivity : 0 < c2/2 * wt q y).trans_le a3)
    have n2 : S0 y ≠ 0 := norm_pos_iff.1 ((by positivity : 0 < c1 * wt n y).trans_le a1)
    have e1 : f lam y / f0 y - 1 = ((S lam y - S0 y) * P0 y - S0 y * (P lam y - P0 y)) / (P lam y * S0 y) := by
      rw [div_sub_one f1, div_eq_div_iff f1 (mul_ne_zero n1 n2), ← g2 y, ← e0 y]
      ring
    rw [e1, norm_div, div_le_iff₀ (norm_pos_iff.2 (mul_ne_zero n1 n2)), norm_mul (P lam y)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have t1 : ‖S lam y - S0 y‖ * ‖P0 y‖ ≤ δ * C2 * (wt n y * wt q y * wt (-1) y) := by
      calc _ ≤ (δ * wt (n-1) y) * (C2 * wt q y) :=
            mul_le_mul b1 (u2 y) (norm_nonneg _) (mul_pos hδ (wt_pos _ _)).le
        _ = _ := by rw [w3]; ring
    have t2 : ‖S0 y‖ * ‖P lam y - P0 y‖ ≤ δ * C1 * (wt n y * wt q y * wt (-1) y) := by
      calc _ ≤ (C1 * wt n y) * (δ * wt (q-1) y) :=
            mul_le_mul (u1 y) b2 (norm_nonneg _) (mul_nonneg hC1 (wt_pos _ _).le)
        _ = _ := by rw [w4]; ring
    have hW : 0 < wt n y * wt q y * wt (-1) y := by positivity
    calc _ ≤ δ * (C2 + C1 + 1) * (wt n y * wt q y * wt (-1) y) := by nlinarith
      _ ≤ ε * (c2/2 * c1) * (wt n y * wt q y * wt (-1) y) := mul_le_mul_of_nonneg_right d2 hW.le
      _ = ε * wt (-1) y * ((c2/2 * wt q y) * (c1 * wt n y)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul a3 a1 (by positivity) (norm_nonneg _)) (by positivity)

/-! ### Finite sums of exponentials -/

theorem exp_half_norm (m : ℤ) (y : ℂ) : ‖Complex.exp (m * y / 2)‖ = Real.exp (m * (y.re / 2)) := by
  rw [Complex.norm_exp]
  congr 1
  have : (m * y / 2 : ℂ) = ((m / 2 : ℝ) : ℂ) * y := by push_cast; ring
  rw [this, Complex.re_ofReal_mul]; ring

theorem exp_half_le {m : ℤ} {b : ℝ} (h : |(m:ℝ)| ≤ b) (y : ℂ) : ‖Complex.exp (m * y / 2)‖ ≤ wt b y := by
  rw [exp_half_norm]
  refine Real.exp_le_exp.2 ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_div, abs_two]
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- Two sums over the exponents |m| ≤ n in e^{my/2} with equal extreme coefficients differ by the order e^{(n-1)|Re y|/2}. -/
theorem degree_diff (n : ℕ) {C C0 : ℤ → ℂ} (h1 : C n = C0 n) (h2 : C (-n) = C0 (-n)) (y : ℂ) :
    ‖(∑ m ∈ Finset.Icc (-n:ℤ) n, C m * Complex.exp (m * y / 2)) - ∑ m ∈ Finset.Icc (-n:ℤ) n, C0 m * Complex.exp (m * y / 2)‖ ≤
      (∑ m ∈ Finset.Icc (-n:ℤ) n, ‖C m - C0 m‖) * wt (n - 1) y := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun m hm => ?_
  rw [← sub_mul, norm_mul]
  have hm' := Finset.mem_Icc.1 hm
  rcases eq_or_ne m n with rfl | h3
  · rw [h1, sub_self, norm_zero, zero_mul, zero_mul]
  rcases eq_or_ne m (-n) with rfl | h4
  · rw [h2, sub_self, norm_zero, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left (exp_half_le ?_ y) (norm_nonneg _)
  have h5 : |m| ≤ n - 1 := abs_le.2 ⟨by omega, by omega⟩
  exact_mod_cast h5

/-- Such a sum with extreme coefficients independent of λ and continuous coefficients has the order e^{n|Re y|/2}. -/
theorem Ord.of_degree (n : ℕ) {C : ℤ → Λ → ℂ} {C0 : ℤ → ℂ} (hC : ∀ m, Tendsto (C m) l (𝓝 (C0 m))) {F0 : ℂ → ℂ} {F : Λ → ℂ → ℂ}
    (h0 : ∀ y, F0 y = ∑ m ∈ Finset.Icc (-n:ℤ) n, C0 m * Complex.exp (m * y / 2))
    (h : ∀ᶠ lam in l, C n lam = C0 n ∧ C (-n) lam = C0 (-n) ∧
      ∀ y, F lam y = ∑ m ∈ Finset.Icc (-n:ℤ) n, C m lam * Complex.exp (m * y / 2)) : Ord l n F0 F := by
  constructor
  · refine ⟨∑ m ∈ Finset.Icc (-n:ℤ) n, ‖C0 m‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun y => ?_⟩
    rw [h0, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun m hm => ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left (exp_half_le ?_ y) (norm_nonneg _)
    have hm' := Finset.mem_Icc.1 hm
    have h5 : |m| ≤ n := abs_le.2 ⟨by omega, by omega⟩
    exact_mod_cast h5
  · intro ε hε
    have h1 : Tendsto (fun lam => ∑ m ∈ Finset.Icc (-n:ℤ) n, ‖C m lam - C0 m‖) l (𝓝 0) := by
      have h2 := tendsto_finsetSum (Finset.Icc (-n:ℤ) n) fun m _ => ((hC m).sub_const (C0 m)).norm
      simpa using h2
    filter_upwards [h, h1.eventually (Iic_mem_nhds hε)] with lam h2 h3 y
    rw [h2.2.2 y, h0 y]
    exact (degree_diff n h2.1 h2.2.1 y).trans (mul_le_mul_of_nonneg_right h3 (wt_pos _ _).le)

end Fus

open Src Fus

/-! ### The input from the finite chain -/

section Structure
variable {ι : Type*} [Fintype ι]

/-- η = iπα. -/
abbrev etaP (α : ℝ) : ℂ := (π*α : ℝ) * Complex.I

/-- The product over the pairs ν, of dimension D_{k_ν}, centre x₀ + iφ_{D_{k_ν}} and displacement λ_ν, of the factors removed from
𝒯_D(y) in (3.22). -/
def remS (α : ℝ) (k : ι → ℕ) (x₀ : ι → ℝ) (D : ℕ) (lam : ι → ℂ) (y : ℂ) : ℂ :=
  ∏ ν, Column.rem Raw.phiH (etaP α) (dimD α (k ν)) D (x₀ ν + phD α (k ν) * Complex.I - y) (lam ν)

/-- M' = Σ (d - 1) over the pairs: the number of down spins, half the number of expanded sites. -/
def downS (α : ℝ) (k : ι → ℕ) : ℕ := ∑ ν, (dimD α (k ν) - 1)

/-- ε_* = (-1)^{pM'}. -/
def epsS (α : ℝ) (p : ℕ) (k : ι → ℕ) : ℂ := (-1) ^ (p * downS α k)

/-- What the passage "Closure and shifts" in the proof of Proposition 4.6 uses from the finite chain.  The table of α = p/s has J
rows, the pair ν has the dimension D_{k_ν}, the centre x₀ + iφ_{D_{k_ν}} and the displacement λ_ν.  For λ in the neighbourhood U
of 0, 𝒯_D(λ; y) is the transfer eigenvalue of dimension D on the simple line of W with the field z, and 𝒯̃_D(λ; y) is the
reduced one. -/
structure FusionP (α : ℝ) (J p : ℕ) (z : ℝ) (k : ι → ℕ) (x₀ : ι → ℝ) (U : Set (ι → ℂ))
    (T Tr : ℕ → (ι → ℂ) → ℂ → ℂ) : Prop where
  /-- The displacements are small. -/
  nhds : U ∈ 𝓝 0
  /-- 𝒯_1 of (3.20), 05_column.tex:96-98: the product of the scalars Q*_{d-1}(r). -/
  first : ∀ lam ∈ U, ∀ y, T 1 lam y = remS α k x₀ 1 lam y
  /-- (3.21) with v = 1, 05_column.tex:106-112. -/
  fusion : ∀ lam ∈ U, ∀ D : ℕ, 2 ≤ D → ∀ y, T D lam (y + etaP α) * T D lam (y - etaP α) =
    T (D+1) lam y * T (D-1) lam y + T 1 lam (y + D * etaP α) * T 1 lam (y - D * etaP α)
  /-- (4.29) with v = 1, 08_easyplane.tex:173-188. -/
  closing : ∀ lam ∈ U, ∀ y, T (dimD α J + 1) lam y = T (dimD α J - 1) lam y +
    2 * epsS α p k * Real.cosh (dimD α J * z / 2) * T 1 lam (y + dimD α J * etaP α)
  /-- The period 2πi of 𝒯_2, by the argument of 05_column.tex:155-158. -/
  period : ∀ lam ∈ U, ∀ y, T 2 lam (y + 2 * π * Complex.I) = T 2 lam y
  /-- The quotient in (3.22), 05_column.tex:113-114. -/
  reduced : ∀ lam ∈ U, ∀ D, 1 ≤ D → ∀ y, T D lam y = Tr D lam y * remS α k x₀ D lam y
  /-- The reduced eigenvalues are entire, (3.22), 05_column.tex:115. -/
  entire : ∀ lam ∈ U, ∀ D, 1 ≤ D → Differentiable ℂ (Tr D lam)
  /-- (3.23) at zero displacement, 05_column.tex:116-117. -/
  vacuum : ∀ D : ℕ, 1 ≤ D → ∀ y, T D 0 y = chi z D *
    ∏ ν, Column.Qs Raw.phiH (etaP α) (dimD α (k ν) - 1) (x₀ ν + phD α (k ν) * Complex.I - y + D * etaP α) *
      Column.Qs Raw.phiH (etaP α) (dimD α (k ν) - 1) (x₀ ν + phD α (k ν) * Complex.I - y - D * etaP α)
  /-- 08_easyplane.tex:214-219: each of the 2M' expanded sites has degree at most one in e^{±y/2}, and the extreme coefficients do
  not depend on the displacements; the coefficients are continuous at λ = 0 on the simple line (05_column.tex:43-46). -/
  degree : ∀ D, 1 ≤ D → ∃ C : ℤ → (ι → ℂ) → ℂ, (∀ m, ContinuousAt (C m) 0) ∧ ∀ lam ∈ U,
    C (2 * downS α k : ℕ) lam = C (2 * downS α k : ℕ) 0 ∧ C (-(2 * downS α k : ℕ)) lam = C (-(2 * downS α k : ℕ)) 0 ∧
      ∀ y, T D lam y = ∑ m ∈ Finset.Icc (-(2 * downS α k : ℕ) : ℤ) (2 * downS α k : ℕ), C m lam * Complex.exp (m * y / 2)

variable {α : ℝ} {J p : ℕ} {z : ℝ} {k : ι → ℕ} {x₀ : ι → ℝ} {U : Set (ι → ℂ)} {T Tr : ℕ → (ι → ℂ) → ℂ → ℂ}

theorem rem_diff (η a lam : ℂ) (d D : ℕ) : Differentiable ℂ fun y => Column.rem Raw.phiH η d D (a - y) lam := by
  have h : Differentiable ℂ Raw.phiH := by unfold Raw.phiH; fun_prop
  unfold Column.rem Column.two
  exact ((Column.Qs_diff h _).comp (by fun_prop)).mul ((Column.Qs_diff h _).comp (by fun_prop))

theorem remS_diff (D : ℕ) (lam : ι → ℂ) : Differentiable ℂ (remS α k x₀ D lam) := by
  unfold remS
  exact Differentiable.fun_finsetProd fun ν _ => rem_diff _ _ _ _ _

theorem remS_ord (D : ℕ) : Ord (𝓝 0) (∑ ν, 2 * ((dimD α (k ν) - D : ℕ) : ℝ)) (remS α k x₀ D 0) (remS α k x₀ D) := by
  have h := Ord.prod (l := 𝓝 (0 : ι → ℂ)) Finset.univ fun ν _ =>
    (rem_ord (etaP α) (x₀ ν + phD α (k ν) * Complex.I) (dimD α (k ν)) D).comp
      ((continuous_apply ν).tendsto' (0 : ι → ℂ) 0 rfl)
  exact h

theorem remS_low (D : ℕ) (lam : ι → ℂ) : Low (∑ ν, 2 * ((dimD α (k ν) - D : ℕ) : ℝ)) (remS α k x₀ D lam) := by
  unfold remS
  exact Low.prod Finset.univ (a := fun ν => 2 * ((dimD α (k ν) - D : ℕ) : ℝ))
    (f := fun ν y => Column.rem Raw.phiH (etaP α) (dimD α (k ν)) D (x₀ ν + phD α (k ν) * Complex.I - y) (lam ν)) fun ν _ =>
    rem_low _ _ _ _ _

/-- 𝒯_0 = 0. -/
def ext0 (T : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ := fun D => if D = 0 then 0 else T D

theorem ext0_zero (T : ℕ → ℂ → ℂ) : ext0 T 0 = 0 := ite_eq_left rfl
theorem ext0_pos (T : ℕ → ℂ → ℂ) {D : ℕ} (hD : 1 ≤ D) : ext0 T D = T D := ite_eq_right (by omega)

namespace FusionP
variable (H : FusionP α J p z k x₀ U T Tr)
include H

theorem zero_mem : (0 : ι → ℂ) ∈ U := mem_of_mem_nhds H.nhds

theorem T_diff {lam : ι → ℂ} (hl : lam ∈ U) {D : ℕ} (hD : 1 ≤ D) : Differentiable ℂ (T D lam) := by
  rw [funext (H.reduced lam hl D hD)]
  exact (H.entire lam hl D hD).mul (remS_diff D lam)

/-- The vacuum eigenvalue attains the order e^{M'|Re y|} at both ends. -/
theorem vac_low {D : ℕ} (hD : 1 ≤ D) : Low (2 * downS α k : ℕ) (T D 0) := by
  have h1 := Low.prod Finset.univ fun ν _ =>
    (Qs_low (etaP α) (x₀ ν + phD α (k ν) * Complex.I + D * etaP α) (dimD α (k ν) - 1)).mul
      (Qs_low (etaP α) (x₀ ν + phD α (k ν) * Complex.I - D * etaP α) (dimD α (k ν) - 1))
  have h2 := (Low.const (Complex.ofReal_ne_zero.2 (chi_pos z hD).ne')).mul h1
  have e : 0 + ∑ ν, (((dimD α (k ν) - 1 : ℕ) : ℝ) + ((dimD α (k ν) - 1 : ℕ) : ℝ)) = ((2 * downS α k : ℕ) : ℝ) := by
    unfold downS
    rw [Finset.sum_add_distrib]
    push_cast; ring
  rw [e] at h2
  have e2 : T D 0 = fun y => (chi z D : ℂ) * ∏ ν,
      Column.Qs Raw.phiH (etaP α) (dimD α (k ν) - 1) (x₀ ν + phD α (k ν) * Complex.I + D * etaP α - y) *
        Column.Qs Raw.phiH (etaP α) (dimD α (k ν) - 1) (x₀ ν + phD α (k ν) * Complex.I - D * etaP α - y) := by
    funext y
    rw [H.vacuum D hD y]
    refine congrArg _ (Finset.prod_congr rfl fun ν _ => ?_)
    rw [show (x₀ ν + phD α (k ν) * Complex.I - y + D * etaP α : ℂ) = x₀ ν + phD α (k ν) * Complex.I + D * etaP α - y by ring,
      show (x₀ ν + phD α (k ν) * Complex.I - y - D * etaP α : ℂ) = x₀ ν + phD α (k ν) * Complex.I - D * etaP α - y by ring]
  rw [e2]
  exact h2

theorem T_low {lam : ι → ℂ} (hl : lam ∈ U) {D : ℕ} (hD : 1 ≤ D) : Low (2 * downS α k : ℕ) (T D lam) := by
  obtain ⟨C, -, h⟩ := H.degree D hD
  obtain ⟨h1, h2, h3⟩ := h lam hl
  obtain ⟨-, -, h4⟩ := h 0 H.zero_mem
  refine (H.vac_low hD).of_near
    (C := ∑ m ∈ Finset.Icc (-(2 * downS α k : ℕ) : ℤ) (2 * downS α k : ℕ), ‖C m lam - C m 0‖) fun y => ?_
  rw [h3 y, h4 y]
  exact degree_diff (2 * downS α k) (C := fun m => C m lam) (C0 := fun m => C m 0) h1 h2 y

/-- The changes of 𝒯_D with the displacements have a lower order at both ends. -/
theorem T_ord {D : ℕ} (hD : 1 ≤ D) : Ord (𝓝 0) (2 * downS α k : ℕ) (T D 0) (T D) := by
  obtain ⟨C, hC, h⟩ := H.degree D hD
  exact Ord.of_degree (2 * downS α k) (C := C) (C0 := fun m => C m 0) (fun m => hC m) (h 0 H.zero_mem).2.2
    (Filter.eventually_of_mem H.nhds h)

theorem chain {lam : ι → ℂ} (hl : lam ∈ U) : Chain1 (etaP α) (ext0 fun D => T D lam) where
  zero y := by rw [ext0_zero]; rfl
  diff D := by
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · rw [ext0_zero]; exact differentiable_const 0
    · rw [ext0_pos _ hD]; exact H.T_diff hl hD
  ne D hD := by rw [ext0_pos _ hD]; exact (H.T_low hl hD).ne
  fus D hD y := by
    rw [ext0_pos _ hD, ext0_pos _ (show 1 ≤ D + 1 by omega), ext0_pos _ le_rfl]
    rcases Nat.eq_or_lt_of_le hD with rfl | h
    · rw [Nat.sub_self, ext0_zero, Pi.zero_apply, mul_zero, zero_add, Nat.cast_one, one_mul]
    · rw [ext0_pos _ (show 1 ≤ D - 1 by omega)]; exact H.fusion lam hl D h y

/-- **(3.21)** for all 1 ≤ v < D. -/
theorem plucker {lam : ι → ℂ} (hl : lam ∈ U) {D v : ℕ} (hv : 1 ≤ v) (h : v < D) (y : ℂ) :
    T D lam (y + v * etaP α) * T D lam (y - v * etaP α) =
      T (D+v) lam y * T (D-v) lam y + T v lam (y + D * etaP α) * T v lam (y - D * etaP α) := by
  have h1 := (H.chain hl).plucker h.le y
  rwa [ext0_pos _ (show 1 ≤ D by omega), ext0_pos _ (show 1 ≤ D + v by omega), ext0_pos _ (show 1 ≤ D - v by omega),
    ext0_pos _ hv] at h1

/-- The period 2πi of all 𝒯_D. -/
theorem period_all {lam : ι → ℂ} (hl : lam ∈ U) {D : ℕ} (hD : 1 ≤ D) (y : ℂ) :
    T D lam (y + 2 * π * Complex.I) = T D lam y := by
  have h1 := (H.chain hl).period (P := 2 * π * Complex.I) (fun y => ?_) (fun y => ?_) D y
  · rwa [ext0_pos _ hD] at h1
  · rw [ext0_pos _ le_rfl, H.first lam hl, H.first lam hl]
    unfold remS
    refine Finset.prod_congr rfl fun ν _ => ?_
    unfold Column.rem Column.two
    generalize (x₀ ν + phD α (k ν) * Complex.I : ℂ) = a
    generalize dimD α (k ν) - 1 = n
    generalize etaP α + lam ν / 2 = b
    have e1 := Qs_per (etaP α) n (a - (y + 2 * π * Complex.I) + b)
    have e2 := Qs_per (etaP α) n (a - (y + 2 * π * Complex.I) - b)
    rw [show a - (y + 2 * π * Complex.I) + b + 2 * π * Complex.I = a - y + b by ring] at e1
    rw [show a - (y + 2 * π * Complex.I) - b + 2 * π * Complex.I = a - y - b by ring] at e2
    rw [e1, e2]
    have h : ((-1:ℂ)^n) * (-1)^n = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-(Column.Qs Raw.phiH (etaP α) n (a - (y + 2 * π * Complex.I) + b) *
      Column.Qs Raw.phiH (etaP α) n (a - (y + 2 * π * Complex.I) - b))) * h
  · rw [ext0_pos _ one_le_two]; exact H.period lam hl y

theorem period_int {lam : ι → ℂ} (hl : lam ∈ U) {D : ℕ} (hD : 1 ≤ D) (m : ℤ) (y : ℂ) :
    T D lam (y + 2 * π * m * Complex.I) = T D lam y := by
  have h : Function.Periodic (T D lam) (2 * π * Complex.I) := H.period_all hl hD
  have h1 := h.int_mul m y
  rwa [show (m : ℂ) * (2 * π * Complex.I) = 2 * π * m * Complex.I by ring] at h1

/-- 𝒯_D depends on the phase modulo 2π. -/
theorem phase {lam : ι → ℂ} (hl : lam ∈ U) {D : ℕ} (hD : 1 ≤ D) {θ θ' : ℝ} (m : ℤ) (h : θ = θ' + 2 * π * m) (x : ℂ) :
    T D lam (x + θ * Complex.I) = T D lam (x + θ' * Complex.I) := by
  rw [← H.period_int hl hD m (x + θ' * Complex.I), h]
  congr 1; push_cast; ring

/-- **(4.29)** for all 1 ≤ v < s. -/
theorem closure (hp : dimD α J * α = p) {lam : ι → ℂ} (hl : lam ∈ U) {v : ℕ} (hv : 1 ≤ v) (h : v < dimD α J) (y : ℂ) :
    T (dimD α J + v) lam y = T (dimD α J - v) lam y +
      2 * epsS α p k * Real.cosh (dimD α J * z / 2) * T v lam (y + dimD α J * etaP α) := by
  have hs : 2 * (dimD α J : ℂ) * etaP α = 2 * π * (p:ℤ) * Complex.I := by
    have : ((dimD α J : ℝ) : ℂ) * (α : ℂ) = ((p:ℝ) : ℂ) := by rw [← Complex.ofReal_mul, hp]
    rw [Complex.ofReal_natCast, Complex.ofReal_natCast] at this
    unfold etaP
    push_cast
    linear_combination (2 * π * Complex.I) * this
  have h1 := (H.chain hl).closure (s := dimD α J) (κ := 2 * epsS α p k * Real.cosh (dimD α J * z / 2))
    (fun y => by rw [hs, ext0_pos _ le_rfl, H.period_int hl le_rfl])
    (fun y => by rw [hs, ext0_pos _ one_le_two, H.period_int hl one_le_two])
    (fun y => by
      rw [ext0_pos _ (show 1 ≤ dimD α J + 1 by omega), ext0_pos _ (show 1 ≤ dimD α J - 1 by omega), ext0_pos _ le_rfl]
      exact H.closing lam hl y) v h.le y
  rwa [ext0_pos _ (show 1 ≤ dimD α J + v by omega), ext0_pos _ (show 1 ≤ dimD α J - v by omega), ext0_pos _ hv] at h1

end FusionP

end Structure

section Table
variable {α : ℝ} {J : ℕ}

/-- Every length v_j > 1 is that of an earlier row, D_i, with the same phase and with a strip of half-width πc_i ≥ πA_j;
every length u_j > 1 is D_i for an earlier row, with the same phase. -/
theorem lengths (h : Adm α J) : ∀ j, 1 ≤ j → j ≤ J →
    ((row α j).v = 1 ∨ ∃ i, 1 ≤ i ∧ i < j ∧ (row α j).v = dimD α i ∧ phV α j = phD α i ∧ (row α j).A ≤ (row α i).c) ∧
    ((row α j).u = 1 ∨ ∃ i, 1 ≤ i ∧ i < j ∧ (row α j).u = dimD α i ∧ phU α j = phD α i)
  | 0 => fun h => absurd h (by norm_num)
  | 1 => fun _ _ => ⟨Or.inl rfl, Or.inl rfl⟩
  | n+2 => fun _ h2 => by
    obtain ⟨ihV, ihU⟩ := lengths h (n+1) (by omega) (by omega)
    have hI := h.inv (n+1) (by omega)
    have e : row α (n+2) = (row α (n+1)).next := rfl
    by_cases hs : (row α (n+1)).d < (row α (n+1)).c
    · have e' := e.trans (Step.next_sw _ hs)
      have pV : phV α (n+2) = phD α (n+1) := by
        unfold phD phU phV tU; rw [e']; simp only [Step.d]; push_cast; ring
      have pU : phU α (n+2) = phV α (n+1) := by unfold phU phV tU; rw [e']; ring
      refine ⟨Or.inr ⟨n+1, by omega, by omega, by rw [e']; rfl, pV, by rw [e']⟩, ?_⟩
      rcases ihV with h3 | ⟨i, a1, a2, a3, a4, a5⟩
      · left; rw [e']; exact h3
      · right; exact ⟨i, a1, by omega, by rw [e']; exact a3, pU.trans a4⟩
    · have e' := e.trans (Step.next_not _ hs)
      have pU : phU α (n+2) = phD α (n+1) := by
        unfold phD phU phV tU; rw [e']; simp only [Step.d]; push_cast; ring
      have pV : phV α (n+2) = phV α (n+1) := by unfold phV; rw [e']
      refine ⟨?_, Or.inr ⟨n+1, by omega, by omega, by rw [e']; rfl, pU⟩⟩
      rcases ihV with h3 | ⟨i, a1, a2, a3, a4, a5⟩
      · left; rw [e']; exact h3
      · right; refine ⟨i, a1, by omega, by rw [e']; exact a3, pV.trans a4, ?_⟩
        rw [e']
        exact (by simp only [Step.d]; linarith [hI.c_pos] : (row α (n+1)).d ≤ (row α (n+1)).A).trans a5

theorem c_anti (h : Adm α J) {i j : ℕ} (h1 : i ≤ j) (h2 : j ≤ J) : (row α j).c ≤ (row α i).c := by
  induction j, h1 using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    refine le_trans ?_ (ih (by omega))
    rw [row_succ h.le_half, Step.next_c]
    exact min_le_left _ _

/-- The end edges of the longer arc D_M and the internal edges of the shorter arc D_m have distance at least
π(d_m + 2c_m - d_M) modulo 2π. -/
theorem edge_sep (h : Adm α J) {m M : ℕ} (h1 : 1 ≤ m) (hm : m ≤ M) (hM : M ≤ J) {l : ℕ} (hl : 0 < l) (hl2 : l < dimD α m)
    (n : ℤ) : π * ((row α m).d + 2 * (row α m).c - (row α M).d) ≤ |edgeD α M 0 - edgeD α m l - 2 * π * n| ∧
      π * ((row α m).d + 2 * (row α m).c - (row α M).d) ≤ |edgeD α M (dimD α M) - edgeD α m l - 2 * π * n| := by
  obtain ⟨y, a1, -, -, a2, -⟩ := edge_coord h h1 (hm.trans hM)
  obtain ⟨b1, ⟨n2, b2⟩, -, -⟩ := edge_signed h (h1.trans hm) hM
  obtain ⟨n1, a3⟩ := a1 l hl2.le
  have a4 := a2 l hl hl2
  have hσ : |(row α M).σ| = 1 := by rcases sg_cases α M with h3 | h3 <;> rw [h3] <;> simp
  have hd := (h.inv M hM).d_nonneg
  have hb : |(row α M).σ * (row α M).d| = (row α M).d := by rw [abs_mul, hσ, one_mul, abs_of_nonneg hd]
  constructor
  · have e : edgeD α M 0 - edgeD α m l - 2 * π * n =
        π * (1 + 2 * ((-n1 - n : ℤ) : ℝ) + (-((row α M).σ * (row α M).d) - y l)) := by
      rw [b1, a3]; push_cast; ring
    rw [e, abs_mul, abs_of_pos Real.pi_pos]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (odd_add_ge _ _)) Real.pi_pos.le
    have := abs_sub (-((row α M).σ * (row α M).d)) (y l)
    rw [abs_neg, hb] at this
    linarith
  · have e : edgeD α M (dimD α M) - edgeD α m l - 2 * π * n =
        π * (1 + 2 * ((n2 - n1 - n : ℤ) : ℝ) + ((row α M).σ * (row α M).d - y l)) := by
      rw [show edgeD α M (dimD α M) = _ from b2, a3]; push_cast; ring
    rw [e, abs_mul, abs_of_pos Real.pi_pos]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (odd_add_ge _ _)) Real.pi_pos.le
    have := abs_sub ((row α M).σ * (row α M).d) (y l)
    rw [hb] at this
    linarith

/-- d_m + 2c_m - d_M > c_m for m ≤ M, since d_M < A_M ≤ A_m. -/
theorem sep_width (h : Adm α J) {m M : ℕ} (hm : m ≤ M) (hM : M ≤ J) :
    (row α m).c < (row α m).d + 2 * (row α m).c - (row α M).d := by
  have h2 := A_anti h hm hM
  have h3 := (h.inv M hM).c_pos
  have e1 : (row α m).d = (row α m).A - (row α m).c := rfl
  have e2 : (row α M).d = (row α M).A - (row α M).c := rfl
  linarith

/-- The product (4.11) of a pair of dimension D_k at the level D_i, with the two phases, has no zero in the closed strip of
half-width πc_i. -/
theorem resid_ne_strip (h : Adm α J) {i k : ℕ} (hi : 1 ≤ i) (hiJ : i ≤ J) (hk : 1 ≤ k) (hkJ : k ≤ J) {w : ℂ}
    (hw : |w.im - (phD α k - phD α i)| ≤ π * (row α i).c) :
    Column.resid Raw.phiH (etaP α) (dimD α k) (dimD α i) w ≠ 0 := by
  have hDk : (dimD α k : ℝ) = (row α k).u + (row α k).v := by unfold dimD; push_cast; ring
  have hDi : (dimD α i : ℝ) = (row α i).u + (row α i).v := by unfold dimD; push_cast; ring
  have key : ∀ l ∈ Finset.Icc 1 (min (dimD α k) (dimD α i) - 1), ∀ n : ℤ,
      π * (row α i).c < |phD α k - phD α i + ((dimD α k : ℝ) + dimD α i - 2 * l) * (π * α) - 2 * π * n| ∧
      π * (row α i).c < |phD α k - phD α i - ((dimD α k : ℝ) + dimD α i - 2 * l) * (π * α) - 2 * π * n| := by
    intro l hl n
    have hl' := Finset.mem_Icc.1 hl
    rcases le_total i k with hik | hik
    · have hD := dimD_mono (α := α) hi hik
      rw [min_eq_right hD] at hl'
      have s1 := sep_width h hik hkJ
      have s2 := (edge_sep h hi hik hkJ (l := dimD α i - l) (by omega) (by omega) n).1
      have s3 := (edge_sep h hi hik hkJ (l := l) (by omega) (by omega) n).2
      have s4 := mul_lt_mul_of_pos_left s1 Real.pi_pos
      constructor
      · refine lt_of_lt_of_le s4 (s2.trans (le_of_eq ?_))
        congr 1
        unfold edgeD
        rw [Nat.cast_sub (by omega), hDk, hDi]
        push_cast; ring
      · refine lt_of_lt_of_le s4 (s3.trans (le_of_eq ?_))
        congr 1
        unfold edgeD
        rw [hDk, hDi]
        push_cast; ring
    · have hD := dimD_mono (α := α) hk hik
      rw [min_eq_left hD] at hl'
      have s1 := (c_anti h hik hiJ).trans_lt (sep_width h hik hiJ)
      have s2 := (edge_sep h hk hik hiJ (l := l) (by omega) (by omega) (-n)).2
      have s3 := (edge_sep h hk hik hiJ (l := dimD α k - l) (by omega) (by omega) (-n)).1
      have s4 := mul_lt_mul_of_pos_left s1 Real.pi_pos
      constructor
      · refine lt_of_lt_of_le s4 (s2.trans (le_of_eq ?_))
        rw [← abs_neg]
        congr 1
        unfold edgeD
        rw [hDk, hDi]
        push_cast; ring
      · refine lt_of_lt_of_le s4 (s3.trans (le_of_eq ?_))
        rw [← abs_neg]
        congr 1
        unfold edgeD
        rw [Nat.cast_sub (by omega), hDk, hDi]
        push_cast; ring
  unfold Column.resid
  refine Finset.prod_ne_zero_iff.2 fun l hl => ?_
  have i1 : (w + ((dimD α k : ℂ) + dimD α i - 2 * l) * etaP α).im = w.im + ((dimD α k : ℝ) + dimD α i - 2 * l) * (π * α) := by
    have e : ((dimD α k : ℂ) + dimD α i - 2 * l) * etaP α =
        ((((dimD α k : ℝ) + dimD α i - 2 * l) * (π * α) : ℝ) : ℂ) * Complex.I := by unfold etaP; push_cast; ring
    rw [e, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  have i2 : (w - ((dimD α k : ℂ) + dimD α i - 2 * l) * etaP α).im = w.im - ((dimD α k : ℝ) + dimD α i - 2 * l) * (π * α) := by
    have e : ((dimD α k : ℂ) + dimD α i - 2 * l) * etaP α =
        ((((dimD α k : ℝ) + dimD α i - 2 * l) * (π * α) : ℝ) : ℂ) * Complex.I := by unfold etaP; push_cast; ring
    rw [e, Complex.sub_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  refine mul_ne_zero (fun h0 => ?_) (fun h0 => ?_)
  · obtain ⟨n, -, hn⟩ := phiH_zero h0
    rw [i1] at hn
    refine absurd hw (not_le.2 (((key l hl n).1).trans_le (le_of_eq ?_)))
    rw [← abs_neg]; congr 1; linear_combination -hn
  · obtain ⟨n, -, hn⟩ := phiH_zero h0
    rw [i2] at hn
    refine absurd hw (not_le.2 (((key l hl n).2).trans_le (le_of_eq ?_)))
    rw [← abs_neg]; congr 1; linear_combination -hn

end Table

/-! ### The relations of one row -/

section Factors
variable {α : ℝ} {N : ℕ∞} {J : ℕ}

theorem phiH_diff : Differentiable ℂ Raw.phiH := by unfold Raw.phiH; fun_prop

theorem sites_diff (a lam : ℂ) (n : ℕ) (θ : ℝ) : Differentiable ℂ fun x => sites α (a - x) lam n θ := by
  unfold sites Column.two
  exact ((Column.Qs_diff phiH_diff _).comp (by fun_prop)).mul ((Column.Qs_diff phiH_diff _).comp (by fun_prop))

theorem cutF_diff (k l : ℕ) (φ : ℝ) (x₀ b lam : ℂ) : Differentiable ℂ fun x => cutF α k l φ x₀ (x + b) lam := by
  have e : (fun x => cutF α k l φ x₀ (x + b) lam) = fun y =>
      Column.rem Raw.phiH (etaP α) (dimD α k) l (x₀ + phD α k * Complex.I - (b + φ * Complex.I) - y) lam := by
    funext x
    unfold cutF
    congr 1; ring
  rw [e]
  exact rem_diff _ _ _ _ _

theorem denR_diff (k j : ℕ) (x₀ lam : ℂ) : Differentiable ℂ fun x => denR α k j x₀ x lam := by
  unfold denR
  simp only [sub_eq_add_neg]
  exact (cutF_diff _ _ _ _ _ _).mul (cutF_diff _ _ _ _ _ _)

theorem denB_diff (k j : ℕ) (x₀ lam : ℂ) : Differentiable ℂ fun x => denB α N k j x₀ x lam := by
  unfold denB
  split_ifs
  · exact denR_diff _ _ _ _
  · simpa using cutF_diff (α := α) k (row α j).v (phV α j) x₀ 0 lam

theorem restR_diff (k j : ℕ) (a lam : ℂ) : Differentiable ℂ fun x => restR α k j (a - x) lam := by
  unfold restR
  split_ifs
  · exact (sites_diff _ _ _ _).mul (sites_diff _ _ _ _)
  · exact (sites_diff _ _ _ _).mul (sites_diff _ _ _ _)
  · exact differentiable_const _

theorem restB_diff (k j : ℕ) (a lam : ℂ) : Differentiable ℂ fun x => restB α N k j (a - x) lam := by
  unfold restB
  split_ifs
  · exact restR_diff _ _ _ _
  · exact sites_diff _ _ _ _
  · exact differentiable_const _

theorem restN_diff (k j : ℕ) (a lam : ℂ) : Differentiable ℂ fun x => restN α k j (a - x) lam := by
  unfold restN
  split_ifs
  · exact sites_diff _ _ _ _
  · exact sites_diff _ _ _ _
  · exact differentiable_const _

/-- In the terminal row the remaining factors of e^{h_j} are the squares of those of e^{l_j}. -/
theorem restR_last (hd : (row α J).d = 0) {k : ℕ} (hk : k ≤ J) (z lam : ℂ) :
    restR α k J z lam = restB α J k J z lam ^ 2 := by
  unfold restR restB
  rw [ite_eq_right (lt_irrefl _)]
  by_cases h1 : J ≤ k
  · obtain rfl : k = J := le_antisymm hk h1
    rw [ite_eq_left le_rfl, ite_eq_left (Or.inl le_rfl), hd, mul_zero, add_zero, sub_zero, sq]
  · rw [ite_eq_right h1]
    by_cases h2 : SameRun α k J
    · rw [ite_eq_left h2, ite_eq_left (Or.inr h2), hd, mul_zero, add_zero, sub_zero, sq]
    · rw [ite_eq_right h2, ite_eq_right (by rintro (h3 | h3); exacts [h1 h3, h2 h3]), one_pow]

theorem denR_last (hd : (row α J).d = 0) (k : ℕ) (x₀ x lam : ℂ) : denR α k J x₀ x lam = denB α J k J x₀ x lam ^ 2 := by
  unfold denR denB
  rw [ite_eq_right (lt_irrefl _), hd, mul_zero, Complex.ofReal_zero, zero_mul, add_zero, sub_zero, sq]

end Factors

section Pairs
variable {ι : Type*} [Fintype ι]

/-- The remaining factors of e^{h_j}, over all pairs. -/
def PR (α : ℝ) (k : ι → ℕ) (x₀ : ι → ℝ) (j : ℕ) (lam : ι → ℂ) (x : ℂ) : ℂ := ∏ ν, restR α (k ν) j (x₀ ν - x) (lam ν)

/-- The remaining factors in the denominator of e^{l_j}, over all pairs. -/
def PB (α : ℝ) (J : ℕ) (k : ι → ℕ) (x₀ : ι → ℝ) (j : ℕ) (lam : ι → ℂ) (x : ℂ) : ℂ := ∏ ν, restB α J (k ν) j (x₀ ν - x) (lam ν)

/-- The remaining factors in the numerator of e^{l_j}, over all pairs. -/
def PN (α : ℝ) (k : ι → ℕ) (x₀ : ι → ℝ) (j : ℕ) (lam : ι → ℂ) (x : ℂ) : ℂ := ∏ ν, restN α (k ν) j (x₀ ν - x) (lam ν)

variable {α : ℝ} {J p : ℕ} {z : ℝ} {k : ι → ℕ} {x₀ : ι → ℝ}

theorem PR_diff (j : ℕ) (lam : ι → ℂ) : Differentiable ℂ (PR α k x₀ j lam) := by
  unfold PR; exact Differentiable.fun_finsetProd fun ν _ => restR_diff _ _ _ _
theorem PB_diff (j : ℕ) (lam : ι → ℂ) : Differentiable ℂ (PB α J k x₀ j lam) := by
  unfold PB; exact Differentiable.fun_finsetProd fun ν _ => restB_diff _ _ _ _
theorem PN_diff (j : ℕ) (lam : ι → ℂ) : Differentiable ℂ (PN α k x₀ j lam) := by
  unfold PN; exact Differentiable.fun_finsetProd fun ν _ => restN_diff _ _ _ _

/-- Far from the centres no factor vanishes. -/
theorem far (x₀ : ι → ℝ) (lam : ι → ℂ) : ∃ x : ℝ, ∀ ν, |(lam ν).re| / 2 < |((x₀ ν : ℂ) - x).re| := by
  have h : ∀ᶠ x : ℝ in atTop, ∀ ν, |(lam ν).re| / 2 < |((x₀ ν : ℂ) - x).re| := by
    refine Filter.eventually_all.2 fun ν => ?_
    filter_upwards [eventually_gt_atTop (x₀ ν + |(lam ν).re| / 2)] with x hx
    rw [← Complex.ofReal_sub, Complex.ofReal_re, abs_sub_comm]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  exact h.exists

variable {U : Set (ι → ℂ)} {T Tr : ℕ → (ι → ℂ) → ℂ → ℂ}

theorem denR_prod_ne (hL : IsLen α J) (hk : ∀ ν, 1 ≤ k ν ∧ k ν ≤ J) {j : ℕ} (hj : 1 ≤ j) (hJ : j ≤ J) (lam : ι → ℂ) :
    ∃ x, ∏ ν, denR α (k ν) j (x₀ ν) x (lam ν) ≠ 0 := by
  obtain ⟨x, hx⟩ := far x₀ lam
  refine ⟨x, Finset.prod_ne_zero_iff.2 fun ν _ => ?_⟩
  rw [← cancel_R hL (hk ν).1 hj (by exact_mod_cast hJ)]
  exact mul_ne_zero (num_ne_re (N := J) (hx ν)).1 (rest_ne_re (N := J) (hx ν)).1

theorem denB_prod_ne (j : ℕ) (lam : ι → ℂ) : ∃ x, ∏ ν, denB α J (k ν) j (x₀ ν) x (lam ν) ≠ 0 := by
  obtain ⟨x, hx⟩ := far x₀ lam
  exact ⟨x, Finset.prod_ne_zero_iff.2 fun ν _ => (num_ne_re (N := J) (hx ν)).2⟩

section Cuts
variable (hL : IsLen α J) (hk : ∀ ν, 1 ≤ k ν ∧ k ν ≤ J) {j : ℕ} (hj : 1 ≤ j) (lam : ι → ℂ) (y : ℂ)
include hL hk

theorem cuts_R (hj : 1 ≤ j) (hJ : j ≤ J) :
    (∏ ν, cutF α (k ν) (dimD α j) (phD α j) (x₀ ν) (y + (π * (row α j).c : ℝ) * Complex.I) (lam ν)) *
      (∏ ν, cutF α (k ν) (dimD α j) (phD α j) (x₀ ν) (y - (π * (row α j).c : ℝ) * Complex.I) (lam ν)) * PR α k x₀ j lam y =
      ∏ ν, denR α (k ν) j (x₀ ν) y (lam ν) := by
  unfold PR
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun ν _ => cancel_R hL (hk ν).1 hj (by exact_mod_cast hJ) _ _ _

omit hL hk in
theorem cuts_V : (∏ ν, cutF α (k ν) (row α j).v (phV α j) (x₀ ν) (y + (π * (row α j).d : ℝ) * Complex.I) (lam ν)) *
      (∏ ν, cutF α (k ν) (row α j).v (phV α j) (x₀ ν) (y - (π * (row α j).d : ℝ) * Complex.I) (lam ν)) =
      ∏ ν, denR α (k ν) j (x₀ ν) y (lam ν) := by
  rw [← Finset.prod_mul_distrib]; rfl

theorem cuts_B (hj : 1 ≤ j) (hJ : j < J) : (∏ ν, cutF α (k ν) (row α j).u (phU α j) (x₀ ν) y (lam ν)) *
      (∏ ν, cutF α (k ν) (dimD α j + (row α j).v) (phD α j + phV α j - π) (x₀ ν) y (lam ν)) * PR α k x₀ j lam y =
      (∏ ν, denR α (k ν) j (x₀ ν) y (lam ν)) * PN α k x₀ j lam y := by
  have hN : (j:ℕ∞) < J := by exact_mod_cast hJ
  unfold PR PN
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ν _ => ?_
  have h1 := cancel_B hL (hk ν).1 (by exact_mod_cast (hk ν).2 : (k ν:ℕ∞) ≤ J) hj hN.le (x₀ ν) y (lam ν)
  unfold numB restB denB at h1
  rwa [ite_eq_left hN, ite_eq_left hN, ite_eq_left hN] at h1

theorem cuts_R_last : (∏ ν, cutF α (k ν) (dimD α J) (phD α J) (x₀ ν) (y + (π * (row α J).c : ℝ) * Complex.I) (lam ν)) *
      (∏ ν, cutF α (k ν) (dimD α J) (phD α J) (x₀ ν) (y - (π * (row α J).c : ℝ) * Complex.I) (lam ν)) *
        PB α J k x₀ J lam y ^ 2 = (∏ ν, denB α J (k ν) J (x₀ ν) y (lam ν)) ^ 2 := by
  obtain ⟨hJ, hd⟩ := hL.last J rfl
  unfold PB
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ν _ => ?_
  rw [← denR_last hd, ← restR_last hd (hk ν).2]
  exact cancel_R hL (hk ν).1 hJ le_rfl _ _ _

theorem cuts_B_last : (∏ ν, cutF α (k ν) (row α J).u (phU α J) (x₀ ν) y (lam ν)) * PB α J k x₀ J lam y =
      (∏ ν, denB α J (k ν) J (x₀ ν) y (lam ν)) * PN α k x₀ J lam y := by
  obtain ⟨hJ, hd⟩ := hL.last J rfl
  unfold PB PN
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ν _ => ?_
  have h1 := cancel_B hL (hk ν).1 (by exact_mod_cast (hk ν).2 : (k ν:ℕ∞) ≤ J) hJ le_rfl (x₀ ν) y (lam ν)
  unfold numB at h1
  rwa [ite_eq_right (lt_irrefl _)] at h1

omit hL hk in
theorem cuts_V_last : (∏ ν, cutF α (k ν) (row α J).v (phV α J) (x₀ ν) y (lam ν)) = ∏ ν, denB α J (k ν) J (x₀ ν) y (lam ν) := by
  refine Finset.prod_congr rfl fun ν _ => ?_
  unfold denB
  rw [ite_eq_right (lt_irrefl _)]

end Cuts

namespace FusionP
variable (H : FusionP α J p z k x₀ U T Tr)
include H

/-- 𝒯̃_1 = 1. -/
theorem Tr_one {lam : ι → ℂ} (hl : lam ∈ U) (y : ℂ) : Tr 1 lam y = 1 :=
  cancel_ne (P := remS α k x₀ 1 lam) (H.entire lam hl 1 le_rfl) (differentiable_const 1) (remS_diff 1 lam).continuous
    (remS_low 1 lam).ne (fun y => by rw [← H.reduced lam hl 1 le_rfl, H.first lam hl, one_mul]) y

/-- **(4.11)** with the phases: the reduced eigenvalues at zero displacement. -/
theorem residual {D : ℕ} (hD : 1 ≤ D) (y : ℂ) : Tr D 0 y = chi z D *
    ∏ ν, Column.resid Raw.phiH (etaP α) (dimD α (k ν)) D (x₀ ν + phD α (k ν) * Complex.I - y) := by
  refine cancel_ne (P := remS α k x₀ D 0) (f := Tr D 0) (g := fun y => chi z D *
    ∏ ν, Column.resid Raw.phiH (etaP α) (dimD α (k ν)) D (x₀ ν + phD α (k ν) * Complex.I - y)) (H.entire 0 H.zero_mem D hD) ?_
    (remS_diff D 0).continuous (remS_low D 0).ne (fun y => ?_) y
  · have := phiH_diff
    unfold Column.resid; fun_prop
  · rw [← H.reduced 0 H.zero_mem D hD, H.vacuum D hD, mul_assoc]
    unfold remS
    rw [← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun ν _ => ?_
    have h1 : 1 ≤ dimD α (k ν) := (v_pos α (k ν)).trans (Nat.le_add_left _ _)
    have h2 := Column.vac_split (ϕ := Raw.phiH) (η := etaP α) (dimD α (k ν) - 1) hD (x₀ ν + phD α (k ν) * Complex.I - y)
    rw [Nat.sub_add_cancel h1] at h2
    exact h2

/-- The reduced eigenvalue of dimension D_i at zero displacement has no zero in the closed strip of half-width πc_i about its
phase. -/
theorem Tr_ne (h : Adm α J) (hk : ∀ ν, 1 ≤ k ν ∧ k ν ≤ J) {i : ℕ} (hi : 1 ≤ i) (hiJ : i ≤ J) {y : ℂ}
    (hy : |y.im - phD α i| ≤ π * (row α i).c) : Tr (dimD α i) 0 y ≠ 0 := by
  have hD : 1 ≤ dimD α i := (v_pos α i).trans (Nat.le_add_left _ _)
  rw [H.residual hD]
  refine mul_ne_zero (Complex.ofReal_ne_zero.2 (chi_pos z hD).ne') (Finset.prod_ne_zero_iff.2 fun ν _ => ?_)
  refine resid_ne_strip h hi hiJ (hk ν).1 (hk ν).2 ?_
  have e : (x₀ ν + phD α (k ν) * Complex.I - y : ℂ).im - (phD α (k ν) - phD α i) = -(y.im - phD α i) := by
    simp
  rwa [e, abs_neg]

/-- The three phase identities of 08_easyplane.tex:200-201 for 𝒯: φ_u ± va ≡ φ_D ± σπc, φ_u ± Da ≡ φ_v ∓ σπd and
φ_{D+v} ≡ φ_u. -/
theorem shifts {lam : ι → ℂ} (hl : lam ∈ U) {j : ℕ} (hj : 1 ≤ j) (x : ℂ) :
    T (dimD α j) lam (x + phU α j * Complex.I + (row α j).v * etaP α) *
        T (dimD α j) lam (x + phU α j * Complex.I - (row α j).v * etaP α) =
      T (dimD α j) lam (x + (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) *
        T (dimD α j) lam (x - (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) ∧
    T (row α j).v lam (x + phU α j * Complex.I + dimD α j * etaP α) *
        T (row α j).v lam (x + phU α j * Complex.I - dimD α j * etaP α) =
      T (row α j).v lam (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) *
        T (row α j).v lam (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) ∧
    T (dimD α j + (row α j).v) lam (x + phU α j * Complex.I) =
      T (dimD α j + (row α j).v) lam (x + (phD α j + phV α j - π : ℝ) * Complex.I) := by
  have hv := v_pos α j
  have hu := u_pos α j hj
  have hD : dimD α j = (row α j).u + (row α j).v := rfl
  obtain ⟨⟨⟨m1, a1⟩, a2⟩, ⟨⟨m2, a3⟩, ⟨m3, a4⟩⟩, -⟩ := phase_shift α j
  obtain ⟨-, ⟨n, hn⟩, -⟩ := phases_int α j
  have hD1 : 1 ≤ dimD α j := by omega
  have e1 := H.phase hl hD1 m1 a1 x
  have e2 : T (dimD α j) lam (x + (phD α j - (row α j).σ * (π * (row α j).c) : ℝ) * Complex.I) =
      T (dimD α j) lam (x + (phU α j - (row α j).v * (π * α) : ℝ) * Complex.I) := by rw [a2]
  have e3 := H.phase hl hv m2 a3 x
  have e4 := H.phase hl hv m3 a4 x
  have b : ∀ (φ : ℝ) (n : ℕ), x + φ * Complex.I + n * etaP α = x + (φ + n * (π * α) : ℝ) * Complex.I ∧
      x + φ * Complex.I - n * etaP α = x + (φ - n * (π * α) : ℝ) * Complex.I := fun φ n => by
    unfold etaP; constructor <;> · push_cast; ring
  have c1 : ∀ (D : ℕ) (φ β : ℝ), T D lam (x + (β : ℝ) * Complex.I + φ * Complex.I) = T D lam (x + (φ + β : ℝ) * Complex.I) :=
    fun D φ β => by congr 1; push_cast; ring
  have c2 : ∀ (D : ℕ) (φ β : ℝ), T D lam (x - (β : ℝ) * Complex.I + φ * Complex.I) = T D lam (x + (φ - β : ℝ) * Complex.I) :=
    fun D φ β => by congr 1; push_cast; ring
  rw [(b _ _).1, (b _ _).2, (b _ _).1, (b _ _).2, ← e1, ← e2, ← e3, ← e4, c1, c2, c1, c2]
  refine ⟨?_, ?_, (H.phase hl (D := dimD α j + (row α j).v) (by omega) (n - 1)
    (by unfold phD; push_cast; linear_combination 2 * hn) x).symm⟩
  · rcases sg_cases α j with hσ | hσ
    · rw [hσ, one_mul]
    · rw [hσ, neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add, mul_comm]
  · rcases sg_cases α j with hσ | hσ
    · rw [hσ, one_mul, mul_comm]
    · rw [hσ, neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add]

/-- (3.21) at row j, with D = u + v and the phases of the table. -/
theorem T_row {lam : ι → ℂ} (hl : lam ∈ U) {j : ℕ} (hj : 1 ≤ j) (x : ℂ) :
    T (dimD α j) lam (x + (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) *
        T (dimD α j) lam (x - (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) =
      T (row α j).u lam (x + phU α j * Complex.I) *
          T (dimD α j + (row α j).v) lam (x + (phD α j + phV α j - π : ℝ) * Complex.I) +
        T (row α j).v lam (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) *
          T (row α j).v lam (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) := by
  have hv := v_pos α j
  have hu := u_pos α j hj
  have hD : dimD α j = (row α j).u + (row α j).v := rfl
  have h1 := H.plucker hl hv (show (row α j).v < dimD α j by omega) (x + phU α j * Complex.I)
  obtain ⟨s1, s2, s3⟩ := H.shifts hl hj x
  rw [show dimD α j - (row α j).v = (row α j).u by omega, s1, s2, s3] at h1
  rw [h1]; ring

/-- In the terminal row φ_u + sa ≡ φ_v. -/
theorem shift_last (hd : (row α J).d = 0) {lam : ι → ℂ} (hl : lam ∈ U) (x : ℂ) :
    T (row α J).v lam (x + phU α J * Complex.I + dimD α J * etaP α) = T (row α J).v lam (x + phV α J * Complex.I) := by
  obtain ⟨-, ⟨⟨m2, a3⟩, -⟩, -⟩ := phase_shift α J
  have e3 := H.phase hl (v_pos α J) m2 a3 x
  rw [hd, mul_zero, mul_zero, sub_zero] at e3
  rw [e3]
  congr 1; unfold etaP; push_cast; ring

/-- (4.29) in the terminal row: F_D(x + iπc) F_D(x - iπc) = F_u² + 2ε_* cosh(γ) F_u F_v + F_v². -/
theorem T_last (hL : IsLen α J) (hp : dimD α J * α = p) {lam : ι → ℂ} (hl : lam ∈ U) (x : ℂ) :
    T (dimD α J) lam (x + (π * (row α J).c : ℝ) * Complex.I + phD α J * Complex.I) *
        T (dimD α J) lam (x - (π * (row α J).c : ℝ) * Complex.I + phD α J * Complex.I) =
      T (row α J).u lam (x + phU α J * Complex.I) ^ 2 + 2 * epsS α p k * Real.cosh (dimD α J * z / 2) *
          T (row α J).u lam (x + phU α J * Complex.I) * T (row α J).v lam (x + phV α J * Complex.I) +
        T (row α J).v lam (x + phV α J * Complex.I) ^ 2 := by
  obtain ⟨hJ, hd⟩ := hL.last J rfl
  have hv := v_pos α J
  have hu := u_pos α J hJ
  have hD : dimD α J = (row α J).u + (row α J).v := rfl
  have h1 := H.T_row hl hJ x
  have h2 := H.closure hp hl hv (show (row α J).v < dimD α J by omega) (x + phU α J * Complex.I)
  rw [show dimD α J - (row α J).v = (row α J).u by omega, H.shift_last hd hl, (H.shifts hl hJ x).2.2] at h2
  rw [h1, h2, hd, mul_zero, Complex.ofReal_zero, zero_mul, add_zero, sub_zero]
  ring

/-- (3.22) at a phase, with the factors in the notation of the pairs. -/
theorem red {lam : ι → ℂ} (hl : lam ∈ U) {D : ℕ} (hD : 1 ≤ D) (φ : ℝ) (x : ℂ) :
    T D lam (x + φ * Complex.I) = Tr D lam (x + φ * Complex.I) * ∏ ν, cutF α (k ν) D φ (x₀ ν) x (lam ν) :=
  H.reduced lam hl D hD _

/-- (3.21) for the reduced eigenvalues in an ordinary row, after the common factors are cancelled. -/
theorem row_ord (hL : IsLen α J) (hk : ∀ ν, 1 ≤ k ν ∧ k ν ≤ J) {lam : ι → ℂ} (hl : lam ∈ U) {j : ℕ} (hj : 1 ≤ j) (hJ : j < J)
    (x : ℂ) : Tr (dimD α j) lam (x + (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) *
        Tr (dimD α j) lam (x - (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) =
      Tr (row α j).u lam (x + phU α j * Complex.I) *
          Tr (dimD α j + (row α j).v) lam (x + (phD α j + phV α j - π : ℝ) * Complex.I) * PN α k x₀ j lam x +
        Tr (row α j).v lam (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) *
          Tr (row α j).v lam (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) * PR α k x₀ j lam x := by
  have hv := v_pos α j
  have hu := u_pos α j hj
  have hD : dimD α j = (row α j).u + (row α j).v := rfl
  have hN : (j:ℕ∞) < J := by exact_mod_cast hJ
  have d1 := H.entire lam hl (dimD α j) (by omega)
  have d2 := H.entire lam hl (row α j).u hu
  have d3 := H.entire lam hl (dimD α j + (row α j).v) (by omega)
  have d4 := H.entire lam hl (row α j).v hv
  refine cancel_ne
    (f := fun x => Tr (dimD α j) lam (x + (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) *
        Tr (dimD α j) lam (x - (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I))
    (g := fun x => Tr (row α j).u lam (x + phU α j * Complex.I) *
          Tr (dimD α j + (row α j).v) lam (x + (phD α j + phV α j - π : ℝ) * Complex.I) * PN α k x₀ j lam x +
        Tr (row α j).v lam (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) *
          Tr (row α j).v lam (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) * PR α k x₀ j lam x)
    (P := fun x => ∏ ν, denR α (k ν) j (x₀ ν) x (lam ν))
    ((d1.comp (by fun_prop)).mul (d1.comp (by fun_prop)))
    ((((d2.comp (by fun_prop)).mul (d3.comp (by fun_prop))).mul (PN_diff j lam)).add
      (((d4.comp (by fun_prop)).mul (d4.comp (by fun_prop))).mul (PR_diff j lam)))
    (Differentiable.fun_finsetProd fun ν _ => denR_diff _ _ _ _).continuous (denR_prod_ne hL hk hj hJ.le lam) (fun y => ?_) x
  have h := H.T_row hl hj y
  rw [H.red hl (by omega), H.red hl (by omega), H.red hl hu, H.red hl (by omega), H.red hl hv, H.red hl hv] at h
  have hR := cuts_R (x₀ := x₀) hL hk lam y hj hJ.le
  have hB := cuts_B (x₀ := x₀) hL hk lam y hj hJ
  have hV := cuts_V (α := α) (k := k) (x₀ := x₀) (j := j) lam y
  generalize (∏ ν, cutF α (k ν) (dimD α j) (phD α j) (x₀ ν) (y + (π * (row α j).c : ℝ) * Complex.I) (lam ν)) = n1 at *
  generalize (∏ ν, cutF α (k ν) (dimD α j) (phD α j) (x₀ ν) (y - (π * (row α j).c : ℝ) * Complex.I) (lam ν)) = n2 at *
  generalize (∏ ν, cutF α (k ν) (row α j).u (phU α j) (x₀ ν) y (lam ν)) = n3 at *
  generalize (∏ ν, cutF α (k ν) (dimD α j + (row α j).v) (phD α j + phV α j - π) (x₀ ν) y (lam ν)) = n4 at *
  generalize (∏ ν, cutF α (k ν) (row α j).v (phV α j) (x₀ ν) (y + (π * (row α j).d : ℝ) * Complex.I) (lam ν)) = n5 at *
  generalize (∏ ν, cutF α (k ν) (row α j).v (phV α j) (x₀ ν) (y - (π * (row α j).d : ℝ) * Complex.I) (lam ν)) = n6 at *
  generalize (∏ ν, denR α (k ν) j (x₀ ν) y (lam ν)) = P at *
  generalize PR α k x₀ j lam y = r at *
  generalize PN α k x₀ j lam y = n at *
  generalize Tr (dimD α j) lam (y + (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) = A at *
  generalize Tr (dimD α j) lam (y - (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) = B at *
  generalize Tr (row α j).u lam (y + phU α j * Complex.I) = C at *
  generalize Tr (dimD α j + (row α j).v) lam (y + (phD α j + phV α j - π : ℝ) * Complex.I) = E at *
  generalize Tr (row α j).v lam (y + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) = F at *
  generalize Tr (row α j).v lam (y - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) = G at *
  linear_combination r * h - A * B * hR + C * E * hB + F * G * r * hV

/-- (4.29) for the reduced eigenvalues in the terminal row. -/
theorem row_last (hL : IsLen α J) (hp : dimD α J * α = p) (hk : ∀ ν, 1 ≤ k ν ∧ k ν ≤ J) {lam : ι → ℂ} (hl : lam ∈ U) (x : ℂ) :
    Tr (dimD α J) lam (x + (π * (row α J).c : ℝ) * Complex.I + phD α J * Complex.I) *
        Tr (dimD α J) lam (x - (π * (row α J).c : ℝ) * Complex.I + phD α J * Complex.I) =
      (Tr (row α J).u lam (x + phU α J * Complex.I) * PN α k x₀ J lam x) ^ 2 + 2 * epsS α p k * Real.cosh (dimD α J * z / 2) *
          (Tr (row α J).u lam (x + phU α J * Complex.I) * PN α k x₀ J lam x) *
          (Tr (row α J).v lam (x + phV α J * Complex.I) * PB α J k x₀ J lam x) +
        (Tr (row α J).v lam (x + phV α J * Complex.I) * PB α J k x₀ J lam x) ^ 2 := by
  obtain ⟨hJ, hd⟩ := hL.last J rfl
  have hv := v_pos α J
  have hu := u_pos α J hJ
  have hD : dimD α J = (row α J).u + (row α J).v := rfl
  have d1 := H.entire lam hl (dimD α J) (by omega)
  have d2 := H.entire lam hl (row α J).u hu
  have d4 := H.entire lam hl (row α J).v hv
  have hn1 := PN_diff (α := α) (k := k) (x₀ := x₀) J lam
  have hb1 := PB_diff (α := α) (J := J) (k := k) (x₀ := x₀) J lam
  refine cancel_ne
    (f := fun x => Tr (dimD α J) lam (x + (π * (row α J).c : ℝ) * Complex.I + phD α J * Complex.I) *
        Tr (dimD α J) lam (x - (π * (row α J).c : ℝ) * Complex.I + phD α J * Complex.I))
    (g := fun x => (Tr (row α J).u lam (x + phU α J * Complex.I) * PN α k x₀ J lam x) ^ 2 +
          2 * epsS α p k * Real.cosh (dimD α J * z / 2) *
          (Tr (row α J).u lam (x + phU α J * Complex.I) * PN α k x₀ J lam x) *
          (Tr (row α J).v lam (x + phV α J * Complex.I) * PB α J k x₀ J lam x) +
        (Tr (row α J).v lam (x + phV α J * Complex.I) * PB α J k x₀ J lam x) ^ 2)
    (P := fun x => (∏ ν, denB α J (k ν) J (x₀ ν) x (lam ν)) ^ 2)
    ((d1.comp (by fun_prop)).mul (d1.comp (by fun_prop))) ?_
    ((Differentiable.fun_finsetProd fun ν _ => denB_diff _ _ _ _).continuous.pow 2) ?_ (fun y => ?_) x
  · have e1 : Differentiable ℂ fun x => Tr (row α J).u lam (x + phU α J * Complex.I) * PN α k x₀ J lam x :=
      (d2.comp (by fun_prop)).mul hn1
    have e2 : Differentiable ℂ fun x => Tr (row α J).v lam (x + phV α J * Complex.I) * PB α J k x₀ J lam x :=
      (d4.comp (by fun_prop)).mul hb1
    exact ((e1.pow 2).add ((e1.const_mul _).mul e2)).add (e2.pow 2)
  · obtain ⟨y, hy⟩ := denB_prod_ne (α := α) (J := J) (k := k) (x₀ := x₀) J lam
    exact ⟨y, pow_ne_zero 2 hy⟩
  have h := H.T_last hL hp hl y
  rw [H.red hl (by omega), H.red hl (by omega), H.red hl hu, H.red hl hv] at h
  have hR := cuts_R_last (x₀ := x₀) hL hk lam y
  have hB := cuts_B_last (x₀ := x₀) hL hk lam y
  have hV := cuts_V_last (α := α) (J := J) (k := k) (x₀ := x₀) lam y
  rw [hV] at h
  generalize (∏ ν, cutF α (k ν) (dimD α J) (phD α J) (x₀ ν) (y + (π * (row α J).c : ℝ) * Complex.I) (lam ν)) = n1 at *
  generalize (∏ ν, cutF α (k ν) (dimD α J) (phD α J) (x₀ ν) (y - (π * (row α J).c : ℝ) * Complex.I) (lam ν)) = n2 at *
  generalize (∏ ν, cutF α (k ν) (row α J).u (phU α J) (x₀ ν) y (lam ν)) = n3 at *
  generalize (∏ ν, denB α J (k ν) J (x₀ ν) y (lam ν)) = P at *
  generalize PB α J k x₀ J lam y = r at *
  generalize PN α k x₀ J lam y = n at *
  generalize Tr (dimD α J) lam (y + (π * (row α J).c : ℝ) * Complex.I + phD α J * Complex.I) = A at *
  generalize Tr (dimD α J) lam (y - (π * (row α J).c : ℝ) * Complex.I + phD α J * Complex.I) = B at *
  generalize Tr (row α J).u lam (y + phU α J * Complex.I) = C at *
  generalize Tr (row α J).v lam (y + phV α J * Complex.I) = F at *
  generalize 2 * epsS α p k * Real.cosh (dimD α J * z / 2) = κ at *
  linear_combination r ^ 2 * h - A * B * hR + (C ^ 2 * (n3 * r + P * n) + κ * C * F * P * r) * hB

/-! ### Values at zero displacement -/

omit H in
theorem Qs_shift (η : ℂ) (n m : ℕ) (w : ℂ) :
    Column.Qs Raw.phiH η n (w - 2 * π * m * Complex.I) = (-1) ^ (m * n) * Column.Qs Raw.phiH η n w := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Qs_per η n (w - 2 * π * (m+1:ℕ) * Complex.I)
    rw [show w - 2 * π * (m+1:ℕ) * Complex.I + 2 * π * Complex.I = w - 2 * π * m * Complex.I by push_cast; ring, ih] at h
    have h1 : ((-1:ℂ)^n) * (-1)^n = 1 := by rw [← mul_pow]; norm_num
    rw [add_mul, one_mul, pow_add]
    linear_combination (-(-1:ℂ)^n) * h - Column.Qs Raw.phiH η n (w - 2 * π * (m+1:ℕ) * Complex.I) * h1

/-- (3.23) in the ratio of an ordinary row. -/
theorem vac_ord {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (y : ℂ) : T u 0 y * T (u + v + v) 0 y * (chi z v : ℂ) ^ 2 =
    chi z u * chi z (u + v + v) * (T v 0 (y + (u + v : ℕ) * etaP α) * T v 0 (y - (u + v : ℕ) * etaP α)) := by
  rw [H.vacuum u hu, H.vacuum (u+v+v) (by omega), H.vacuum v hv, H.vacuum v hv]
  have e : (∏ ν, Column.Qs Raw.phiH (etaP α) (dimD α (k ν) - 1) (x₀ ν + phD α (k ν) * Complex.I - y + u * etaP α) *
        Column.Qs Raw.phiH (etaP α) (dimD α (k ν) - 1) (x₀ ν + phD α (k ν) * Complex.I - y - u * etaP α)) *
      (∏ ν, Column.Qs Raw.phiH (etaP α) (dimD α (k ν) - 1) (x₀ ν + phD α (k ν) * Complex.I - y + (u+v+v:ℕ) * etaP α) *
        Column.Qs Raw.phiH (etaP α) (dimD α (k ν) - 1) (x₀ ν + phD α (k ν) * Complex.I - y - (u+v+v:ℕ) * etaP α)) =
      (∏ ν, Column.Qs Raw.phiH (etaP α) (dimD α (k ν) - 1)
          (x₀ ν + phD α (k ν) * Complex.I - (y + (u+v:ℕ) * etaP α) + v * etaP α) *
        Column.Qs Raw.phiH (etaP α) (dimD α (k ν) - 1)
          (x₀ ν + phD α (k ν) * Complex.I - (y + (u+v:ℕ) * etaP α) - v * etaP α)) *
      (∏ ν, Column.Qs Raw.phiH (etaP α) (dimD α (k ν) - 1)
          (x₀ ν + phD α (k ν) * Complex.I - (y - (u+v:ℕ) * etaP α) + v * etaP α) *
        Column.Qs Raw.phiH (etaP α) (dimD α (k ν) - 1)
          (x₀ ν + phD α (k ν) * Complex.I - (y - (u+v:ℕ) * etaP α) - v * etaP α)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ν _ => ?_
    generalize (x₀ ν + phD α (k ν) * Complex.I : ℂ) = a
    rw [show a - (y + (u+v:ℕ) * etaP α) + v * etaP α = a - y - u * etaP α by push_cast; ring,
      show a - (y + (u+v:ℕ) * etaP α) - v * etaP α = a - y - (u+v+v:ℕ) * etaP α by push_cast; ring,
      show a - (y - (u+v:ℕ) * etaP α) + v * etaP α = a - y + (u+v+v:ℕ) * etaP α by push_cast; ring,
      show a - (y - (u+v:ℕ) * etaP α) - v * etaP α = a - y + u * etaP α by push_cast; ring]
    ring
  linear_combination (chi z u * chi z (u+v+v) * (chi z v : ℂ) ^ 2) * e

/-- (3.23) in the ratio of the terminal row, with the sign ε_* from the period 2sη = 2πip. -/
theorem vac_last {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hp : ((u + v : ℕ) : ℝ) * α = p) (y : ℂ) :
    chi z u * T v 0 (y + (u + v : ℕ) * etaP α) = epsS α p k * chi z v * T u 0 y := by
  have hs : 2 * ((u + v : ℕ) : ℂ) * etaP α = 2 * π * p * Complex.I := by
    have : (((u + v : ℕ) : ℝ) : ℂ) * (α : ℂ) = ((p:ℝ) : ℂ) := by rw [← Complex.ofReal_mul, hp]
    rw [Complex.ofReal_natCast, Complex.ofReal_natCast] at this
    unfold etaP
    push_cast at this ⊢
    linear_combination (2 * π * Complex.I) * this
  rw [H.vacuum u hu, H.vacuum v hv]
  have e : (∏ ν, Column.Qs Raw.phiH (etaP α) (dimD α (k ν) - 1)
          (x₀ ν + phD α (k ν) * Complex.I - (y + (u+v:ℕ) * etaP α) + v * etaP α) *
        Column.Qs Raw.phiH (etaP α) (dimD α (k ν) - 1)
          (x₀ ν + phD α (k ν) * Complex.I - (y + (u+v:ℕ) * etaP α) - v * etaP α)) = epsS α p k *
      (∏ ν, Column.Qs Raw.phiH (etaP α) (dimD α (k ν) - 1) (x₀ ν + phD α (k ν) * Complex.I - y + u * etaP α) *
        Column.Qs Raw.phiH (etaP α) (dimD α (k ν) - 1) (x₀ ν + phD α (k ν) * Complex.I - y - u * etaP α)) := by
    have e0 : epsS α p k = ∏ ν, (-1:ℂ) ^ (p * (dimD α (k ν) - 1)) := by
      unfold epsS downS; rw [Finset.mul_sum, Finset.prod_pow_eq_pow_sum]
    rw [e0, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ν _ => ?_
    generalize (x₀ ν + phD α (k ν) * Complex.I : ℂ) = a
    have h := Qs_shift (etaP α) (dimD α (k ν) - 1) p (a - y + u * etaP α)
    rw [show a - (y + (u+v:ℕ) * etaP α) + v * etaP α = a - y - u * etaP α by push_cast; ring,
      show a - (y + (u+v:ℕ) * etaP α) - v * etaP α = a - y + u * etaP α - 2 * π * p * Complex.I by
        rw [← hs]; push_cast; ring, h]
    ring
  rw [e]; ring

/-- The numerator and the denominator of e^{l_j} at zero displacement in an ordinary row. -/
theorem zero_ord (hL : IsLen α J) (hk : ∀ ν, 1 ≤ k ν ∧ k ν ≤ J) {j : ℕ} (hj : 1 ≤ j) (hJ : j < J) (x : ℂ) :
    Tr (row α j).u 0 (x + phU α j * Complex.I) *
        Tr (dimD α j + (row α j).v) 0 (x + (phD α j + phV α j - π : ℝ) * Complex.I) * PN α k x₀ j 0 x *
          (chi z (row α j).v : ℂ) ^ 2 =
      chi z (row α j).u * chi z (dimD α j + (row α j).v) *
        (Tr (row α j).v 0 (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) *
          Tr (row α j).v 0 (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) * PR α k x₀ j 0 x) := by
  have hv := v_pos α j
  have hu := u_pos α j hj
  have hl := H.zero_mem
  have d2 := H.entire 0 hl (row α j).u hu
  have d3 := H.entire 0 hl (dimD α j + (row α j).v) (by omega)
  have d4 := H.entire 0 hl (row α j).v hv
  refine cancel_ne
    (f := fun x => Tr (row α j).u 0 (x + phU α j * Complex.I) *
        Tr (dimD α j + (row α j).v) 0 (x + (phD α j + phV α j - π : ℝ) * Complex.I) * PN α k x₀ j 0 x *
          (chi z (row α j).v : ℂ) ^ 2)
    (g := fun x => chi z (row α j).u * chi z (dimD α j + (row α j).v) *
        (Tr (row α j).v 0 (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) *
          Tr (row α j).v 0 (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) * PR α k x₀ j 0 x))
    (P := fun x => ∏ ν, denR α (k ν) j (x₀ ν) x ((0 : ι → ℂ) ν))
    ((((d2.comp (by fun_prop)).mul (d3.comp (by fun_prop))).mul (PN_diff j 0)).mul_const _)
    ((((d4.comp (by fun_prop)).mul (d4.comp (by fun_prop))).mul (PR_diff j 0)).const_mul _)
    (Differentiable.fun_finsetProd fun ν _ => denR_diff _ _ _ _).continuous (denR_prod_ne hL hk hj hJ.le 0) (fun y => ?_) x
  have h := H.vac_ord hu hv (y + phU α j * Complex.I)
  obtain ⟨-, s2, s3⟩ := H.shifts hl hj y
  rw [show (row α j).u + (row α j).v = dimD α j from rfl, s2, s3, H.red hl hu, H.red hl (by omega), H.red hl hv,
    H.red hl hv] at h
  have hB := cuts_B (x₀ := x₀) hL hk 0 y hj hJ
  have hV := cuts_V (α := α) (k := k) (x₀ := x₀) (j := j) 0 y
  generalize (∏ ν, cutF α (k ν) (row α j).u (phU α j) (x₀ ν) y ((0 : ι → ℂ) ν)) = n3 at *
  generalize (∏ ν, cutF α (k ν) (dimD α j + (row α j).v) (phD α j + phV α j - π) (x₀ ν) y ((0 : ι → ℂ) ν)) = n4 at *
  generalize (∏ ν, cutF α (k ν) (row α j).v (phV α j) (x₀ ν) (y + (π * (row α j).d : ℝ) * Complex.I) ((0 : ι → ℂ) ν)) = n5 at *
  generalize (∏ ν, cutF α (k ν) (row α j).v (phV α j) (x₀ ν) (y - (π * (row α j).d : ℝ) * Complex.I) ((0 : ι → ℂ) ν)) = n6 at *
  generalize (∏ ν, denR α (k ν) j (x₀ ν) y ((0 : ι → ℂ) ν)) = P at *
  generalize PR α k x₀ j 0 y = r at *
  generalize PN α k x₀ j 0 y = n at *
  generalize Tr (row α j).u 0 (y + phU α j * Complex.I) = C at *
  generalize Tr (dimD α j + (row α j).v) 0 (y + (phD α j + phV α j - π : ℝ) * Complex.I) = E at *
  generalize Tr (row α j).v 0 (y + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) = F at *
  generalize Tr (row α j).v 0 (y - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) = G at *
  linear_combination r * h - C * E * (chi z (row α j).v : ℂ) ^ 2 * hB +
    chi z (row α j).u * chi z (dimD α j + (row α j).v) * F * G * r * hV

/-- The numerator and the denominator of e^{l_j} at zero displacement in the terminal row. -/
theorem zero_last (hL : IsLen α J) (hp : dimD α J * α = p) (hk : ∀ ν, 1 ≤ k ν ∧ k ν ≤ J) (x : ℂ) :
    chi z (row α J).u * (Tr (row α J).v 0 (x + phV α J * Complex.I) * PB α J k x₀ J 0 x) =
      epsS α p k * chi z (row α J).v * (Tr (row α J).u 0 (x + phU α J * Complex.I) * PN α k x₀ J 0 x) := by
  obtain ⟨hJ, hd⟩ := hL.last J rfl
  have hv := v_pos α J
  have hu := u_pos α J hJ
  have hl := H.zero_mem
  have d2 := H.entire 0 hl (row α J).u hu
  have d4 := H.entire 0 hl (row α J).v hv
  refine cancel_ne
    (f := fun x => chi z (row α J).u * (Tr (row α J).v 0 (x + phV α J * Complex.I) * PB α J k x₀ J 0 x))
    (g := fun x => epsS α p k * chi z (row α J).v * (Tr (row α J).u 0 (x + phU α J * Complex.I) * PN α k x₀ J 0 x))
    (P := fun x => ∏ ν, denB α J (k ν) J (x₀ ν) x ((0 : ι → ℂ) ν))
    (((d4.comp (by fun_prop)).mul (PB_diff J 0)).const_mul _) (((d2.comp (by fun_prop)).mul (PN_diff J 0)).const_mul _)
    (Differentiable.fun_finsetProd fun ν _ => denB_diff _ _ _ _).continuous (denB_prod_ne J 0) (fun y => ?_) x
  have h := H.vac_last hu hv hp (y + phU α J * Complex.I)
  rw [show (row α J).u + (row α J).v = dimD α J from rfl, H.shift_last hd hl, H.red hl hu, H.red hl hv] at h
  have hB := cuts_B_last (x₀ := x₀) hL hk 0 y
  have hV := cuts_V_last (α := α) (J := J) (k := k) (x₀ := x₀) 0 y
  rw [hV] at h
  generalize (∏ ν, cutF α (k ν) (row α J).u (phU α J) (x₀ ν) y ((0 : ι → ℂ) ν)) = n3 at *
  generalize (∏ ν, denB α J (k ν) J (x₀ ν) y ((0 : ι → ℂ) ν)) = P at *
  generalize PB α J k x₀ J 0 y = r at *
  generalize PN α k x₀ J 0 y = n at *
  generalize Tr (row α J).u 0 (y + phU α J * Complex.I) = C at *
  generalize Tr (row α J).v 0 (y + phV α J * Complex.I) = F at *
  linear_combination r * h + epsS α p k * chi z (row α J).v * C * hB

end FusionP

end Pairs

#print axioms Fus.Chain1.plucker
#print axioms Fus.Chain1.closure
#print axioms Fus.ratio_small
#print axioms FusionP.plucker
#print axioms FusionP.closure
#print axioms FusionP.row_ord
#print axioms FusionP.row_last
#print axioms FusionP.zero_ord
#print axioms FusionP.zero_last

end XXZ.AnnalsGibbs.TBA.Plane
end
