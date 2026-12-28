import AnnalsGibbs.ClaudeTBAArith
import AnnalsGibbs.ClaudeTBALarge

/-!
Definition 1.1 (def:rows) and Lemma 4.4 (lem:fus-arithmetic) (01_statement.tex, l. 85-115, and 08_arithmetic.tex, l. 34-64),
stated with explicit formulas.

A stage of the algorithm is a pair of triples U = (u, A, σ), V = (v, B, -σ) with A ≥ B.  `pair α j` is stage j ≥ 1,
`entry α j` is the j-th recorded triple, `theta α j r` and `phase α j` are the angles and the phase (1.5).  The definitions of
this file use only Mathlib; the lemmas before the theorems identify them with the definitions of the library.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Set
open scoped Real Classical

namespace XXZ.AnnalsGibbs.TBA.Main
open Plane

/-! ### The algorithm -/

/-- The two triples U = (u, A, σ) and V = (v, B, -σ) of one stage: lengths, remainders and signs. -/
structure Pair where
  u : ℕ
  A : ℝ
  σ : ℝ
  v : ℕ
  B : ℝ

/-- The rule of Definition 1.1 for A > B: U is replaced by (u+v, A-B, σ), and the two triples are ordered again by decreasing
remainder.  If A-B = B the triple just updated stays first. -/
def Pair.next (p : Pair) : Pair :=
  if p.A - p.B < p.B then ⟨p.v, p.B, -p.σ, p.u + p.v, p.A - p.B⟩ else ⟨p.u + p.v, p.A - p.B, p.σ, p.v, p.B⟩

/-- Stage j ≥ 1: the rule is applied j-1 times to the initial triples U = (1, 1-α, +1), V = (1, α, -1). -/
def pair (α : ℝ) (j : ℕ) : Pair := Pair.next^[j-1] ⟨1, 1-α, 1, 1, α⟩

/-- Stage j is reached: A_i > B_i for 1 ≤ i < j. -/
def Reached (α : ℝ) (j : ℕ) : Prop := ∀ i, 1 ≤ i → i < j → (pair α i).B < (pair α i).A

/-- The algorithm stops at stage J: A_J = B_J for the first time. -/
def StopsAt (α : ℝ) (J : ℕ) : Prop := 1 ≤ J ∧ Reached α J ∧ (pair α J).A = (pair α J).B

/-- A recorded triple (u, A, σ): length, remainder and sign. -/
structure Triple where
  u : ℕ
  A : ℝ
  σ : ℝ

/-- There is a j-th recorded triple, j ≥ 1: one triple is recorded at each stage with A > B, two at the stage with A = B. -/
def Listed (α : ℝ) (j : ℕ) : Prop := 1 ≤ j ∧ Reached α (j-1)

/-- The j-th recorded triple: U at stage j if it is reached, and V at stage j-1 if the algorithm stops there. -/
def entry (α : ℝ) (j : ℕ) : Triple :=
  if Reached α j then ⟨(pair α j).u, (pair α j).A, (pair α j).σ⟩ else ⟨(pair α (j-1)).v, (pair α (j-1)).B, -(pair α (j-1)).σ⟩

/-- (1.5): the angles θ_{j,r} = -π(1-σA) + (2r-1)a, 1 ≤ r ≤ u, a = πα, of the j-th recorded triple (u, A, σ). -/
def theta (α : ℝ) (j r : ℕ) : ℝ := -(π * (1 - (entry α j).σ * (entry α j).A)) + (2*r - 1) * (π*α)

/-- (1.5): the phase φ_j = π(1-σA) - ua of the j-th recorded triple; the parity is e^{iφ_j}. -/
def phase (α : ℝ) (j : ℕ) : ℝ := π * (1 - (entry α j).σ * (entry α j).A) - (entry α j).u * (π*α)

/-- The lengths for all 0 < α < 1: those at 1-α if α > 1/2. -/
def lenR (α : ℝ) (j : ℕ) : ℕ := if α ≤ 1/2 then (entry α j).u else (entry (1-α) j).u

/-- The angles for all 0 < α < 1: for α > 1/2 those at 1-α, translated by π and in reversed order. -/
def thetaR (α : ℝ) (j r : ℕ) : ℝ := if α ≤ 1/2 then theta α j r else theta (1-α) j ((entry (1-α) j).u + 1 - r) + π

/-- The distance of an angle from π modulo 2π. -/
def distPi (x : ℝ) : ℝ := ⨅ n : ℤ, |x - π - 2 * π * n|

/-! ### Comparison with the library -/

theorem pair_succ (α : ℝ) {j : ℕ} (hj : 1 ≤ j) : pair α (j+1) = (pair α j).next := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  unfold pair
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Function.iterate_succ_apply']

theorem pair_eq (α : ℝ) : ∀ j : ℕ, 1 ≤ j → (pair α j).u = (row α j).u ∧ (pair α j).A = (row α j).A ∧ (pair α j).σ = (row α j).σ ∧
    (pair α j).v = (row α j).v ∧ (pair α j).B = (row α j).c
  | 0 => fun h => absurd h (by norm_num)
  | 1 => fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | n+2 => fun _ => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := pair_eq α (n+1) (Nat.succ_pos n)
    have e : row α (n+2) = (row α (n+1)).next := rfl
    rw [pair_succ α (Nat.succ_pos n), e]
    unfold Pair.next Step.next Step.d
    rw [h1, h2, h3, h4, h5]
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

variable {α : ℝ}

theorem lt_iff_d {i : ℕ} (hi : 1 ≤ i) : (pair α i).B < (pair α i).A ↔ 0 < (row α i).d := by
  obtain ⟨-, h2, -, -, h5⟩ := pair_eq α i hi
  rw [h2, h5]; exact sub_pos.symm

theorem reached_iff (h0 : 0 < α) (h : α ≤ 1/2) (j : ℕ) : Reached α j ↔ (j:ℕ∞) ≤ len α := by
  have hL := isLen_len h0 h
  constructor
  · intro hr
    by_contra hn
    obtain ⟨J, hJ⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt (not_le.1 hn))
    obtain ⟨h1, h2⟩ := hL.last J hJ.symm
    rw [← hJ] at hn
    have h3 := (lt_iff_d h1).1 (hr J h1 (by exact_mod_cast not_le.1 hn))
    exact h3.ne' h2
  · intro hj i h1 h2
    exact (lt_iff_d h1).2 (hL.d_pos i h1 (lt_of_lt_of_le (by exact_mod_cast h2) hj))

theorem Reached.adm (h0 : 0 < α) (h : α ≤ 1/2) {j : ℕ} (hj : 1 ≤ j) (hr : Reached α j) : Adm α j :=
  (isLen_len h0 h).adm hj ((reached_iff h0 h j).1 hr)

theorem stopsAt_iff (h0 : 0 < α) (h : α ≤ 1/2) (J : ℕ) : StopsAt α J ↔ Complete α J := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨-, e2, -, -, e5⟩ := pair_eq α J h1
    exact ⟨h2.adm h0 h h1, by unfold Step.d; rw [← e2, ← e5, h3, sub_self]⟩
  · intro hC
    obtain ⟨-, e2, -, -, e5⟩ := pair_eq α J hC.one_le
    refine ⟨hC.one_le, fun i h1 h2 => (lt_iff_d h1).2 (hC.d_pos i h1 h2), ?_⟩
    rw [e2, e5]; exact sub_eq_zero.1 hC.d_last

/-- The j-th recorded triple as a species of the library. -/
def kind (α : ℝ) (j : ℕ) : Species := if Reached α j then .U j else .V (j-1)

theorem listed_mem (h0 : 0 < α) (h : α ≤ 1/2) {j : ℕ} (hj : Listed α j) : (kind α j).mem (len α) := by
  have hL := isLen_len h0 h
  unfold kind
  split_ifs with hr
  · exact ⟨hj.1, (reached_iff h0 h j).1 hr⟩
  · have h1 := (reached_iff h0 h (j-1)).1 hj.2
    have h2 : ¬ (j:ℕ∞) ≤ len α := fun h3 => hr ((reached_iff h0 h j).2 h3)
    have hj2 : 2 ≤ j := by
      by_contra h3
      exact hr fun i h4 h5 => absurd h5 (by omega)
    refine ⟨by omega, le_antisymm h1 ?_⟩
    obtain ⟨J, hJ⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt (not_le.1 h2))
    rw [← hJ] at h2 ⊢
    have h3 : J < j := by exact_mod_cast not_le.1 h2
    exact_mod_cast (by omega : J ≤ j - 1)

theorem entry_eq {j : ℕ} (hj : Listed α j) : (entry α j).u = (kind α j).len α ∧ (entry α j).A = (kind α j).wid α ∧
    (entry α j).σ = (kind α j).sg α := by
  unfold entry kind
  split_ifs with hr
  · obtain ⟨e1, e2, e3, -, -⟩ := pair_eq α j hj.1
    exact ⟨e1, e2, e3⟩
  · have hj2 : 2 ≤ j := by
      by_contra h3
      exact hr fun i h4 h5 => absurd h5 (by have := hj.1; omega)
    obtain ⟨-, -, e3, e4, e5⟩ := pair_eq α (j-1) (by omega)
    exact ⟨e4, e5, congrArg Neg.neg e3⟩

/-- The recorded triples are the species of the library. -/
def listEquiv (h0 : 0 < α) (h : α ≤ 1/2) : {j : ℕ // Listed α j} ≃ Sp (len α) := by
  refine Equiv.ofBijective (fun j => ⟨kind α j.1, listed_mem h0 h j.2⟩) ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ e
    have e1 : kind α i = kind α j := congrArg Subtype.val e
    refine Subtype.ext ?_
    change i = j
    have key : ∀ {i : ℕ}, Listed α i → ¬ Reached α i → 2 ≤ i := fun {i} hi hr => by
      by_contra h3
      exact hr fun k h4 h5 => absurd h5 (by have := hi.1; omega)
    unfold kind at e1
    split_ifs at e1 with h1 h2 h2
    · exact Species.U.inj e1
    · have h3 := Species.V.inj e1
      have h4 := key hi h1
      have h5 := key hj h2
      omega
  · rintro ⟨i, hi⟩
    cases i with
    | U j =>
      have hr := (reached_iff h0 h j).2 hi.2
      exact ⟨⟨j, hi.1, fun i h1 h2 => hr i h1 (by omega)⟩, Subtype.ext (ite_eq_left hr)⟩
    | V J =>
      have h1 : Reached α J := (reached_iff h0 h J).2 hi.2.le
      have h2 : ¬ Reached α (J+1) := fun h3 => by
        have h4 := (reached_iff h0 h (J+1)).1 h3
        rw [← hi.2] at h4
        have : J + 1 ≤ J := by exact_mod_cast h4
        omega
      refine ⟨⟨J+1, Nat.succ_pos J, by rw [Nat.add_sub_cancel]; exact h1⟩, Subtype.ext ?_⟩
      change kind α (J+1) = Species.V J
      unfold kind
      rw [ite_eq_right h2, Nat.add_sub_cancel]

theorem theta_eq {j : ℕ} (hj : Listed α j) (r : ℕ) : theta α j r = angle α (kind α j) r := by
  obtain ⟨-, e2, e3⟩ := entry_eq hj
  unfold theta angle
  rw [e2, e3]

theorem phase_eq {j : ℕ} (hj : Listed α j) : phase α j = (kind α j).phase α := by
  obtain ⟨e1, e2, e3⟩ := entry_eq hj
  unfold phase Species.phase
  rw [e1, e2, e3]

/-! ### Definition 1.1 -/

/-- **Definition 1.1, the stages** (01_statement.tex, l. 86-94 and 113).  For 0 < α ≤ 1/2 every stage that is reached has
σ = ±1, 0 < B ≤ A, lengths u, v ≥ 1, and uB + vA = 1. -/
theorem definition_1_1_stage (h0 : 0 < α) (h : α ≤ 1/2) {j : ℕ} (hj : 1 ≤ j) (hr : Reached α j) :
    ((pair α j).σ = 1 ∨ (pair α j).σ = -1) ∧ 0 < (pair α j).B ∧ (pair α j).B ≤ (pair α j).A ∧
      1 ≤ (pair α j).u ∧ 1 ≤ (pair α j).v ∧ (pair α j).u * (pair α j).B + (pair α j).v * (pair α j).A = 1 := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := pair_eq α j hj
  have hI := (hr.adm h0 h hj).inv j le_rfl
  rw [e1, e2, e3, e4, e5]
  exact ⟨sg_cases α j, hI.c_pos, hI.c_le, u_pos α j hj, hI.v_pos, hI.det⟩

/-- **Definition 1.1, the list for rational α** (01_statement.tex, l. 91-94 and 113-115).  Let α = p/s in lowest terms,
0 < α ≤ 1/2.  The algorithm stops at a stage J, and the list has J+1 triples: U at the stages 1, …, J and then V at stage J.
The last remainders are 1/s, 1/s, the last lengths satisfy u + v = s, and pu ≡ -σ, pv ≡ σ modulo s. -/
theorem definition_1_1_rational {p s : ℕ} (hs : 0 < s) (hc : Nat.Coprime p s) (hα : α = p / s) (h0 : 0 < α) (h : α ≤ 1/2) :
    ∃ J, StopsAt α J ∧ (∀ j, Listed α j ↔ 1 ≤ j ∧ j ≤ J + 1) ∧
      (∀ j, 1 ≤ j → j ≤ J → entry α j = ⟨(pair α j).u, (pair α j).A, (pair α j).σ⟩) ∧
      entry α (J+1) = ⟨(pair α J).v, (pair α J).B, -(pair α J).σ⟩ ∧
      (pair α J).A = 1 / s ∧ (pair α J).B = 1 / s ∧ (pair α J).u + (pair α J).v = s ∧
      (∃ m : ℤ, (p:ℝ) * (pair α J).u = -(pair α J).σ + m * s) ∧ ∃ m : ℤ, (p:ℝ) * (pair α J).v = (pair α J).σ + m * s := by
  obtain ⟨J, hC⟩ := exists_complete p s hs hα h0 h
  have hS := (stopsAt_iff h0 h J).2 hC
  have hn : ¬ Reached α (J+1) := fun h1 => (h1 J hS.1 (Nat.lt_succ_self J)).ne hS.2.2.symm
  have hr : ∀ j, j ≤ J → Reached α j := fun j hj i h1 h2 => hS.2.1 i h1 (by omega)
  obtain ⟨e1, e2, e3, e4, e5⟩ := pair_eq α J hS.1
  obtain ⟨h1, h2, ⟨p', h3, h4, m, h5⟩, -⟩ := last_pair hC
  have hs' : 0 < (row α J).u + (row α J).v := Nat.add_pos_right _ (v_pos α J)
  have h6 : (p:ℤ) = p' ∧ (s:ℤ) = (((row α J).u + (row α J).v : ℕ) : ℤ) := by
    refine Rat.div_int_inj (by exact_mod_cast hs) (by exact_mod_cast hs') ?_ ?_ ?_
    · simpa using hc
    · exact Int.isCoprime_iff_gcd_eq_one.1 h4
    · have h7 : ((p:ℝ) / s) = p' / ((row α J).u + (row α J).v : ℕ) := hα.symm.trans h3
      refine Rat.cast_injective (α := ℝ) ?_
      push_cast at h7 ⊢
      exact h7
  have hsum : (row α J).u + (row α J).v = s := by exact_mod_cast h6.2.symm
  have hσ : ((if (row α J).σ = 1 then 1 else -1 : ℤ) : ℝ) = (row α J).σ := by
    rcases sg_cases α J with e | e
    · rw [ite_eq_left e, e]; norm_num
    · rw [ite_eq_right (by rw [e]; norm_num), e]; norm_num
  have h8 : (p:ℝ) * (row α J).u = -(row α J).σ + m * s := by
    have h9 : (((row α J).u : ℤ) * p' : ℤ) = ((- (if (row α J).σ = 1 then 1 else -1) + m * (s:ℤ) : ℤ)) := by
      rw [h5, hsum]
    have h10 := congrArg (Int.cast : ℤ → ℝ) h9
    push_cast at h10
    rw [← h6.1] at h10
    push_cast at h10 hσ
    rw [hσ] at h10
    linarith
  refine ⟨J, hS, fun j => ⟨fun hj => ⟨hj.1, ?_⟩, fun hj => ⟨hj.1, hr _ (by omega)⟩⟩, fun j _ hj => ite_eq_left (hr j hj),
    ?_, ?_, ?_, ?_, ⟨m, ?_⟩, ⟨p - m, ?_⟩⟩
  · by_contra h7
    exact hn fun i h8 h9 => hj.2 i h8 (by omega)
  · unfold entry
    rw [ite_eq_right hn, Nat.add_sub_cancel]
  · rw [e2, h1, hsum]
  · rw [e5, h2, hsum]
  · rw [e1, e4, hsum]
  · rw [e1, e3, h8]
  · have h9 : ((row α J).u : ℝ) + (row α J).v = s := by exact_mod_cast hsum
    rw [e4, e3]
    push_cast
    linear_combination (p:ℝ) * h9 - h8

/-- **Definition 1.1, the list for irrational α** (01_statement.tex, l. 88-93; 08_easyplane.tex, l. 405): every stage is reached
and U is recorded at each of them. -/
theorem definition_1_1_irrational (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) (j : ℕ) :
    Reached α j ∧ (Listed α j ↔ 1 ≤ j) ∧ entry α j = ⟨(pair α j).u, (pair α j).A, (pair α j).σ⟩ := by
  have hr : ∀ j, Reached α j := fun j => (reached_iff h0 h j).2 (by rw [(len_eq_top_iff h0 h).2 hi]; exact le_top)
  exact ⟨hr j, ⟨fun hj => hj.1, fun hj => ⟨hj, hr _⟩⟩, ite_eq_left (hr j)⟩

/-- **Definition 1.1, (1.5) and (1.4)** (01_statement.tex, l. 78-81, 96-102 and 109-112).  For every recorded triple the phase φ_j
is a multiple of π, and modulo 2π the angles are θ_{j,r} = φ_j + (2r-1-u_j)πα.  The first two phases are 0 and π, and the phase of
(u+v, A-B, σ) is φ_U + φ_V - π. -/
theorem definition_1_1_angles {j : ℕ} (hj : Listed α j) :
    (∃ n : ℤ, phase α j = n * π) ∧
    (∀ r : ℕ, ((theta α j r : ℝ) : AddCircle (2*π)) = ((phase α j + (2*r - 1 - (entry α j).u) * (π*α) : ℝ) : AddCircle (2*π))) ∧
    π * (1 - 1 * (1-α)) - (1:ℕ) * (π*α) = 0 ∧ π * (1 - (-1) * α) - (1:ℕ) * (π*α) = π ∧
    ∀ (u v : ℕ) (A B σ : ℝ), π * (1 - σ*(A-B)) - (u+v:ℕ) * (π*α) =
      (π * (1 - σ*A) - u * (π*α)) + (π * (1 - (-σ)*B) - v * (π*α)) - π := by
  refine ⟨?_, fun r => ?_, by push_cast; ring, by push_cast; ring, fun u v A B σ => by push_cast; ring⟩
  · rw [phase_eq hj]; exact (kind α j).phase_int
  · rw [phase_eq hj, theta_eq hj, (entry_eq hj).1]; exact angle_eq α (kind α j) r

/-- **Definition 1.1 for all 0 < α < 1** (01_statement.tex, l. 103-105), in the form (1.4): modulo 2π the angles of a string of
length u are φ + (2r-1-u)πα, 1 ≤ r ≤ u, in this order.  For α ≤ 1/2 the parity e^{iφ} is e^{iφ_j}, and for α > 1/2 it is
(-1)^u e^{iφ_j} with u and φ_j from the list at 1-α.  The densities at α > 1/2 (l. 105-106) are those at 1-α with the parameters
(-b, z); they are written out in `ClaudeTBAMainH3` and `ClaudeTBAMainI3`. -/
theorem definition_1_1_large {j : ℕ} (hj : if α ≤ 1/2 then Listed α j else Listed (1-α) j) :
    ∃ φ : ℝ, (∃ n : ℤ, φ = n * π) ∧
      Complex.exp (φ * Complex.I) = (if α ≤ 1/2 then Complex.exp (phase α j * Complex.I)
        else (-1) ^ (entry (1-α) j).u * Complex.exp (phase (1-α) j * Complex.I)) ∧
      ∀ r : ℕ, 1 ≤ r → r ≤ lenR α j →
        ((thetaR α j r : ℝ) : AddCircle (2*π)) = ((φ + (2*r - 1 - lenR α j) * (π*α) : ℝ) : AddCircle (2*π)) := by
  by_cases h : α ≤ 1/2
  · rw [ite_eq_left h] at hj ⊢
    refine ⟨phase α j, (definition_1_1_angles hj).1, rfl, fun r _ _ => ?_⟩
    have e1 : thetaR α j r = theta α j r := ite_eq_left h
    have e2 : lenR α j = (entry α j).u := ite_eq_left h
    rw [e1, e2]
    exact (definition_1_1_angles hj).2.1 r
  · rw [ite_eq_right h] at hj ⊢
    have hl : Ang.lenR α (kind (1-α) j) = lenR α j := by
      unfold Ang.lenR lenR
      rw [ite_eq_right h, ite_eq_right h, (entry_eq hj).1]
    refine ⟨Ang.phaseR α (kind (1-α) j), Ang.phaseR_int α _, ?_, fun r h1 h2 => ?_⟩
    · rw [Ang.parityR (not_le.1 h), (entry_eq hj).1, phase_eq hj]
    · have e1 : thetaR α j r = Ang.angleR α (kind (1-α) j) r := by
        unfold thetaR Ang.angleR
        rw [ite_eq_right h, ite_eq_right h, theta_eq hj, (entry_eq hj).1]
      rw [e1, ← hl]
      exact Ang.angleR_eq _ h1 (by rw [hl]; exact h2)

/-! ### Lemma 4.4 -/

/-- **Lemma 4.4, first assertion** (08_arithmetic.tex, l. 57-59, with the arcs of l. 7-8 and 42-44).  Edges are angles modulo
2π, a step is the rotation by 2πα. A segment of m ≥ 1 steps from the edge θ has distinct end edges at the same distance from π
and all interior edges farther from π if and only if m is the length u and θ = -π(1-σA) modulo 2π for one of the recorded
triples (u, A, σ). -/
theorem lemma_4_4_arcs (h0 : 0 < α) (h : α ≤ 1/2) (θ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (distPi (θ + 2*m*(π*α)) = distPi θ ∧ (∀ n : ℤ, 2*m*(π*α) ≠ 2*π*n) ∧
      ∀ k : ℕ, 0 < k → k < m → distPi θ < distPi (θ + 2*k*(π*α))) ↔
    ∃ j, Listed α j ∧ m = (entry α j).u ∧ ∃ n : ℤ, θ = -(π * (1 - (entry α j).σ * (entry α j).A)) + 2*π*n := by
  have h1 := tied_arcs (isLen_len h0 h) θ m
  constructor
  · rintro ⟨a1, a2, a3⟩
    obtain ⟨i, hi, e1, n, e2⟩ := h1.1 ⟨hm, a1, a2, a3⟩
    obtain ⟨⟨j, hj⟩, e⟩ := (listEquiv h0 h).surjective ⟨i, hi⟩
    have e' : kind α j = i := congrArg Subtype.val e
    obtain ⟨b1, b2, b3⟩ := entry_eq hj
    rw [e'] at b1 b2 b3
    exact ⟨j, hj, by rw [b1, e1], n, by rw [b2, b3, e2]⟩
  · rintro ⟨j, hj, e1, n, e2⟩
    obtain ⟨b1, b2, b3⟩ := entry_eq hj
    have h2 := h1.2 ⟨kind α j, listed_mem h0 h hj, by rw [e1, b1], n, by rw [e2, b2, b3]⟩
    exact ⟨h2.tied, h2.distinct, h2.inside⟩

/-- **Lemma 4.4, second assertion** (08_arithmetic.tex, l. 59-62).  At a stage with A > B put t = π(1-σA) and g = t + 2vπα.
Then g = π(1-σ(A-2B)) modulo 2π.  Among the edges t + 2kπα, k ≥ 1, the first one at least as close to π as t is g, and it is
strictly closer. -/
theorem lemma_4_4_first_closer (h0 : 0 < α) (h : α ≤ 1/2) {j : ℕ} (hj : 1 ≤ j) (hr : Reached α j)
    (hd : (pair α j).B < (pair α j).A) :
    let t := π * (1 - (pair α j).σ * (pair α j).A)
    let g := t + 2 * (pair α j).v * (π*α)
    (∃ n : ℤ, g = π * (1 - (pair α j).σ * ((pair α j).A - 2 * (pair α j).B)) + 2*π*n) ∧ distPi g < distPi t ∧
      ∀ k : ℕ, 0 < k → k < (pair α j).v → distPi t < distPi (t + 2*k*(π*α)) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := pair_eq α j hj
  have hA := hr.adm h0 h hj
  have hI := hA.inv j le_rfl
  obtain ⟨h1, h2, h3, h4, h5⟩ := first_closer hA hj le_rfl ((lt_iff_d hj).1 hd)
  simp only [e2, e3, e4, e5]
  have hpi := Real.pi_pos
  refine ⟨h1, ?_, fun k hk hk2 => ?_⟩
  · change dpi (tU α j + 2 * (row α j).v * (π*α)) < dpi (tU α j)
    rw [h2, h3]; exact mul_lt_mul_of_pos_left h4 hpi
  · refine lt_of_lt_of_le ?_ (h5 k hk hk2)
    change dpi (tU α j) < _
    rw [h2]
    exact mul_lt_mul_of_pos_left (by linarith [hI.c_pos]) hpi

/-- **Lemma 4.4, last assertion** (08_arithmetic.tex, l. 57-59 and 62-63).  Let α = p/s in lowest terms.  The last pair has
A = B = 1/s, lengths u, v with u + v = s and up ≡ -σ modulo s.  Its two arcs are complementary: the arc of U runs in u steps
from -t to t, t = π(1-σA), and the arc of V in s-u steps from t to -t modulo 2π. -/
theorem lemma_4_4_last_pair {p s : ℕ} (hs : 0 < s) (hc : Nat.Coprime p s) (hα : α = p / s) (h0 : 0 < α) (h : α ≤ 1/2)
    {J : ℕ} (hJ : StopsAt α J) :
    (pair α J).A = 1 / s ∧ (pair α J).B = 1 / s ∧ (pair α J).u + (pair α J).v = s ∧
      (∃ m : ℤ, ((pair α J).u : ℝ) * p = -(pair α J).σ + m * s) ∧
      -(π * (1 - -(pair α J).σ * (pair α J).B)) = π * (1 - (pair α J).σ * (pair α J).A) - 2*π := by
  obtain ⟨J', hS, -, -, -, h1, h2, h3, ⟨m, h4⟩, -⟩ := definition_1_1_rational hs hc hα h0 h
  have e : J = J' := by
    rcases lt_trichotomy J J' with h5 | h5 | h5
    · exact absurd hJ.2.2 (hS.2.1 J hJ.1 h5).ne'
    · exact h5
    · exact absurd hS.2.2 (hJ.2.1 J' hS.1 h5).ne'
  subst e
  exact ⟨h1, h2, h3, ⟨m, by rw [mul_comm]; exact h4⟩, by rw [h1, h2]; ring⟩

/-- **The example of 08_arithmetic.tex, l. 10-31**: for α = 3/7 the stages have the residues (4,3), (3,1), (2,1), (1,1) in units
of 1/7, the lengths (1,1), (1,2), (3,2), (5,2) and the signs (+,-), (-,+), (-,+), (-,+), and the algorithm stops at stage 4. -/
theorem example_three_sevenths : pair (3/7) 1 = ⟨1, 4/7, 1, 1, 3/7⟩ ∧ pair (3/7) 2 = ⟨1, 3/7, -1, 2, 1/7⟩ ∧
    pair (3/7) 3 = ⟨3, 2/7, -1, 2, 1/7⟩ ∧ pair (3/7) 4 = ⟨5, 1/7, -1, 2, 1/7⟩ ∧ StopsAt (3/7) 4 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := table_three_sevenths
  have key : ∀ (j : ℕ) (u v : ℕ) (A σ c : ℝ), 1 ≤ j → row (3/7) j = ⟨u, A, σ, v, c⟩ → pair (3/7) j = ⟨u, A, σ, v, c⟩ := by
    intro j u v A σ c hj e
    obtain ⟨e1, e2, e3, e4, e5⟩ := pair_eq (3/7) j hj
    rw [e] at e1 e2 e3 e4 e5
    have h0 : pair (3/7) j = ⟨(pair (3/7) j).u, (pair (3/7) j).A, (pair (3/7) j).σ, (pair (3/7) j).v, (pair (3/7) j).B⟩ := rfl
    rw [h0, e1, e2, e3, e4, e5]
  exact ⟨key 1 _ _ _ _ _ (by norm_num) h1, key 2 _ _ _ _ _ (by norm_num) h2, key 3 _ _ _ _ _ (by norm_num) h3,
    key 4 _ _ _ _ _ (by norm_num) h4, (stopsAt_iff (by norm_num) (by norm_num) 4).2 h5⟩

#print axioms definition_1_1_stage
#print axioms definition_1_1_rational
#print axioms definition_1_1_irrational
#print axioms definition_1_1_angles
#print axioms definition_1_1_large
#print axioms lemma_4_4_arcs
#print axioms lemma_4_4_first_closer
#print axioms lemma_4_4_last_pair
#print axioms example_three_sevenths

end XXZ.AnnalsGibbs.TBA.Main
end
