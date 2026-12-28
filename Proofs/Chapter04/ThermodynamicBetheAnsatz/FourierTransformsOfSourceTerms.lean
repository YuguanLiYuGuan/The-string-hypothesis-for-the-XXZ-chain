import AnnalsGibbs.ClaudeTBAEdges
import AnnalsGibbs.ClaudeTBASource
import AnnalsGibbs.ClaudeTBASrcD
import AnnalsGibbs.ClaudeTBABare
import AnnalsGibbs.ClaudeTBAResp

/-!
The scalar factors in the proof of Proposition 4.6 (08_easyplane.tex, "Scalar factors") and the first formula of (4.30).

One pair of dimension K = D_k centred at x₀ + iφ_{D_k} with the displacement λ gives two sites with the arguments
r = ζ - y ± (η + λ/2).  By (3.22) it contributes the factor ∏ Q*_{K-l}(r) to 𝒯_l(y) for l < K, and no factor for l ≥ K.  The
quotients that define h_j and l_j contain such factors for the lengths u, v, D = u + v and D + v of row j.  Equal factors are
cancelled first.  The angles of the remaining ones are separated from 2πℤ, so the quotient has no zero and no pole for
real x₀ - x and small λ.  The derivative in λ telescopes on the two sites, and (iπ)⁻¹∂_λ of the logarithms at λ = 0 are
functions r'_j, B'_j of x₀ - x with the transforms in (4.30).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Classical

namespace XXZ.AnnalsGibbs.TBA.Plane.Src

variable {α : ℝ} {N : ℕ∞}

/-! ### Lengths of the rows before and after row k -/

/-- D_j = u_j + v_j. -/
def dimD (α : ℝ) (j : ℕ) : ℕ := (row α j).u + (row α j).v

theorem dimD_mono {j k : ℕ} (h1 : 1 ≤ j) (h : j ≤ k) : dimD α j ≤ dimD α k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have e : dimD α (k+1) = dimD α k + (row α k).v := next_length α (h1.trans hk)
    omega

/-- D_j + v_j ≤ D_k for j < k. -/
theorem dimD_lt {j k : ℕ} (h1 : 1 ≤ j) (h : j < k) : dimD α j + (row α j).v ≤ dimD α k := by
  have e : dimD α (j+1) = dimD α j + (row α j).v := next_length α h1
  rw [← e]
  exact dimD_mono (by omega) h

/-- The rows after row k: later in the run (v, c, σ) are those of row k and u ≥ D_k, in the first row of the next run
(u, A, -σ) are (v_k, c_k, σ_k) and v ≥ D_k, and afterwards both lengths are at least D_k. -/
theorem row_after (hL : IsLen α N) {k : ℕ} (hk : 1 ≤ k) {j : ℕ} (hj : k < j) : (j:ℕ∞) ≤ N →
    (SameRun α k j → (row α j).v = (row α k).v ∧ (row α j).c = (row α k).c ∧ (row α j).σ = (row α k).σ ∧
      dimD α k ≤ (row α j).u) ∧
    (NextRun α k j → (row α j).u = (row α k).v ∧ (row α j).A = (row α k).c ∧ (row α j).σ = -(row α k).σ ∧
      dimD α k ≤ (row α j).v) ∧
    (¬ SameRun α k j → ¬ NextRun α k j → dimD α k ≤ (row α j).u ∧ dimD α k ≤ (row α j).v) := by
  induction j, hj using Nat.le_induction with
  | base =>
    intro hN
    have hlt : (k:ℕ∞) < N := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) hN
    have hd := hL.d_pos k hk hlt
    have e := row_succ hL.le_half k
    by_cases hs : (row α k).d < (row α k).c
    · have hsw : (row α k).sw := ⟨hd, hs⟩
      rw [Step.next_sw _ hs] at e
      refine ⟨fun h => absurd hsw (h.2 k le_rfl (Nat.lt_succ_self k)), fun _ => ?_, fun _ h => absurd ?_ h⟩
      · rw [e]; exact ⟨rfl, rfl, rfl, le_rfl⟩
      · exact ⟨Nat.lt_succ_self k, hsw, fun i a b => absurd (show i < k from b) (not_lt.2 a)⟩
    · have hns : ¬ (row α k).sw := fun h => hs h.2
      rw [Step.next_not _ hs] at e
      refine ⟨fun _ => ?_, fun h => absurd h.2.1 hns, fun h _ => absurd ?_ h⟩
      · rw [e]; exact ⟨rfl, rfl, rfl, le_rfl⟩
      · exact ⟨Nat.lt_succ_self k, fun i a b => by rwa [show i = k by omega]⟩
  | succ j hj ih =>
    intro hN
    have hkj : k < j := hj
    have hlt : (j:ℕ∞) < N := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self j) hN
    obtain ⟨i1, i2, i3⟩ := ih hlt.le
    have hd := hL.d_pos j (by omega) hlt
    have e := row_succ hL.le_half j
    by_cases hs : (row α j).d < (row α j).c
    · have hsw : (row α j).sw := ⟨hd, hs⟩
      rw [Step.next_sw _ hs] at e
      by_cases hR : SameRun α k j
      · obtain ⟨a1, a2, a3, a4⟩ := i1 hR
        refine ⟨fun h => absurd hsw (h.2 j hkj.le (Nat.lt_succ_self j)), fun _ => ?_, fun _ h => absurd ?_ h⟩
        · rw [e]; exact ⟨a1, a2, by rw [a3], a4.trans (Nat.le_add_right _ _)⟩
        · exact ⟨by omega, hsw, fun i a b => hR.2 i a b⟩
      · have hb : dimD α k ≤ (row α j).v := by
          by_cases hX : NextRun α k j
          · exact (i2 hX).2.2.2
          · exact (i3 hR hX).2
        refine ⟨fun h => absurd hsw (h.2 j hkj.le (Nat.lt_succ_self j)),
          fun h => absurd ⟨hkj, fun i a b => h.2.2 i a b⟩ hR, fun _ _ => ?_⟩
        rw [e]; exact ⟨hb, hb.trans (Nat.le_add_left _ _)⟩
    · have hns : ¬ (row α j).sw := fun h => hs h.2
      rw [Step.next_not _ hs] at e
      by_cases hR : SameRun α k j
      · obtain ⟨a1, a2, a3, a4⟩ := i1 hR
        refine ⟨fun _ => ?_, fun h => absurd h.2.1 hns, fun h _ => absurd ?_ h⟩
        · rw [e]; exact ⟨a1, a2, a3, a4.trans (Nat.le_add_right _ _)⟩
        · refine ⟨by omega, fun i a b => ?_⟩
          rcases Nat.lt_or_eq_of_le (show i ≤ j by omega) with h4 | h4
          · exact hR.2 i a h4
          · rwa [h4]
      · have hb : dimD α k ≤ (row α j).v := by
          by_cases hX : NextRun α k j
          · exact (i2 hX).2.2.2
          · exact (i3 hR hX).2
        refine ⟨fun h => absurd ⟨hkj, fun i a b => h.2 i a (by omega)⟩ hR, fun h => absurd h.2.1 hns, fun _ _ => ?_⟩
        rw [e]; exact ⟨hb.trans (Nat.le_add_left _ _), hb⟩

theorem not_next_of_same {k j : ℕ} (h : SameRun α k j) : ¬ NextRun α k j := fun h2 =>
  h.2 (j-1) (by have := h.1; omega) (by have := h.1; omega) h2.2.1

/-! ### The removed factors -/

/-- The factors that a pair of dimension D_k, centred at x₀ + iφ_{D_k} with the displacement λ, removes from
F_l(y) = 𝒯_l(y + iφ) in (3.22): the product of Q*_{D_k-l}(r) over its two sites if l < D_k, and one if l ≥ D_k. -/
def cutF (α : ℝ) (k l : ℕ) (φ : ℝ) (x₀ y lam : ℂ) : ℂ :=
  Column.rem Raw.phiH ((π*α : ℝ) * Complex.I) (dimD α k) l (x₀ + phD α k * Complex.I - (y + φ * Complex.I)) lam

/-- The product of Q*_n(r) over the two sites r = z + iθ ± (η + λ/2) of a pair. -/
def sites (α : ℝ) (z lam : ℂ) (n : ℕ) (θ : ℝ) : ℂ :=
  Column.two ((π*α : ℝ) * Complex.I) (Column.Qs Raw.phiH ((π*α : ℝ) * Complex.I) n) (z + θ * Complex.I) lam

section pair
variable (α : ℝ) (z lam : ℂ)

theorem sites_zero (θ : ℝ) : sites α z lam 0 θ = 1 := by
  unfold sites Column.two; rw [Column.Qs_zero, Column.Qs_zero, one_mul]

/-- Equal shifts cancel separately on each of the two sites by means of this identity. -/
theorem sites_add (p q : ℕ) (θ : ℝ) : sites α z lam (p+q) θ =
    sites α z lam p (θ + q * (π*α)) * sites α z lam q (θ - p * (π*α)) := by
  unfold sites Column.two
  have e1 : z + θ * Complex.I + ((π*α : ℝ) * Complex.I + lam/2) + q * ((π*α : ℝ) * Complex.I) =
      z + ((θ + q * (π*α) : ℝ) : ℂ) * Complex.I + ((π*α : ℝ) * Complex.I + lam/2) := by push_cast; ring
  have e2 : z + θ * Complex.I + ((π*α : ℝ) * Complex.I + lam/2) - p * ((π*α : ℝ) * Complex.I) =
      z + ((θ - p * (π*α) : ℝ) : ℂ) * Complex.I + ((π*α : ℝ) * Complex.I + lam/2) := by push_cast; ring
  have e3 : z + θ * Complex.I - ((π*α : ℝ) * Complex.I + lam/2) + q * ((π*α : ℝ) * Complex.I) =
      z + ((θ + q * (π*α) : ℝ) : ℂ) * Complex.I - ((π*α : ℝ) * Complex.I + lam/2) := by push_cast; ring
  have e4 : z + θ * Complex.I - ((π*α : ℝ) * Complex.I + lam/2) - p * ((π*α : ℝ) * Complex.I) =
      z + ((θ - p * (π*α) : ℝ) : ℂ) * Complex.I - ((π*α : ℝ) * Complex.I + lam/2) := by push_cast; ring
  rw [Column.Qs_add, Column.Qs_add, e1, e2, e3, e4, mul_mul_mul_comm]

theorem phiH_per (w : ℂ) : Raw.phiH (w + 2 * π * Complex.I) = - Raw.phiH w := by
  unfold Raw.phiH
  rw [show (w + 2 * π * Complex.I) / 2 = w/2 + π * Complex.I by ring, Complex.sinh_add_pi_mul_I]

theorem Qs_per (η : ℂ) (n : ℕ) (u : ℂ) :
    Column.Qs Raw.phiH η n (u + 2 * π * Complex.I) = (-1)^n * Column.Qs Raw.phiH η n u := by
  unfold Column.Qs
  have h : ∀ i ∈ Finset.range n, Raw.phiH (u + 2 * π * Complex.I + ((n:ℂ) - 1 - 2*(i:ℂ)) * η) =
      (-1) * Raw.phiH (u + ((n:ℂ) - 1 - 2*(i:ℂ)) * η) := fun i _ => by
    rw [add_right_comm, phiH_per]; ring
  rw [Finset.prod_congr rfl h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

/-- The two sites together have period 2π in θ. -/
theorem sites_per (n : ℕ) : Function.Periodic (sites α z lam n) (2 * π) := by
  intro θ
  unfold sites Column.two
  generalize ((π*α : ℝ) * Complex.I : ℂ) = η
  have e1 : z + ((θ + 2 * π : ℝ) : ℂ) * Complex.I + (η + lam/2) = z + θ * Complex.I + (η + lam/2) + 2 * π * Complex.I := by
    push_cast; ring
  have e2 : z + ((θ + 2 * π : ℝ) : ℂ) * Complex.I - (η + lam/2) = z + θ * Complex.I - (η + lam/2) + 2 * π * Complex.I := by
    push_cast; ring
  rw [e1, e2, Qs_per, Qs_per]
  have h : ((-1:ℂ)^n) * (-1)^n = 1 := by rw [← mul_pow]; norm_num
  linear_combination (Column.Qs Raw.phiH η n (z + θ * Complex.I + (η + lam/2)) *
    Column.Qs Raw.phiH η n (z + θ * Complex.I - (η + lam/2))) * h

theorem sites_mod {n : ℕ} {θ θ' : ℝ} (m : ℤ) (h : θ = θ' + 2 * π * m) : sites α z lam n θ = sites α z lam n θ' := by
  rw [h, mul_comm (2*π)]; exact (sites_per α z lam n).int_mul m θ'

/-- The product over the two phases θ ± β depends on β up to the sign. -/
theorem sites_sg {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (n : ℕ) (θ β : ℝ) :
    sites α z lam n (θ + σ * β) * sites α z lam n (θ - σ * β) = sites α z lam n (θ + β) * sites α z lam n (θ - β) := by
  rcases hσ with rfl | rfl
  · rw [one_mul]
  · rw [show θ + -1 * β = θ - β by ring, show θ - -1 * β = θ + β by ring, mul_comm]

end pair

/-! ### The factors in the quotients of row j -/

/-- The phases used in the quotients: φ_u ± va ≡ φ_D ± σπc, φ_u ± Da ≡ φ_v ∓ σπd and φ_D ± Da ≡ π ∓ σπd modulo 2π. -/
theorem phase_shift (α : ℝ) (j : ℕ) :
    ((∃ m : ℤ, phD α j + (row α j).σ * (π * (row α j).c) = phU α j + (row α j).v * (π*α) + 2 * π * m) ∧
      phD α j - (row α j).σ * (π * (row α j).c) = phU α j - (row α j).v * (π*α)) ∧
    ((∃ m : ℤ, phV α j - (row α j).σ * (π * (row α j).d) = phU α j + dimD α j * (π*α) + 2 * π * m) ∧
      ∃ m : ℤ, phV α j + (row α j).σ * (π * (row α j).d) = phU α j - dimD α j * (π*α) + 2 * π * m) ∧
    phD α j + dimD α j * (π*α) = π - (row α j).σ * (π * (row α j).d) ∧
      ∃ m : ℤ, phD α j - dimD α j * (π*α) = π + (row α j).σ * (π * (row α j).d) + 2 * π * m := by
  obtain ⟨⟨m1, h1⟩, ⟨m2, h2⟩, ⟨m3, h3⟩⟩ := phases_int α j
  have hD : (dimD α j : ℝ) = (row α j).u + (row α j).v := by unfold dimD; push_cast; ring
  rw [hD]
  unfold phD at h3 ⊢
  unfold phU tU at h1 h3 ⊢
  unfold phV at h2 h3 ⊢
  unfold Step.d
  refine ⟨⟨⟨m2-1, ?_⟩, by ring⟩, ⟨⟨m2-1, ?_⟩, ⟨1-m1, ?_⟩⟩, by ring, ⟨m3-1, ?_⟩⟩
  · push_cast; linear_combination 2 * h2
  · push_cast; linear_combination 2 * h2
  · push_cast; linear_combination (-2) * h1
  · push_cast; linear_combination 2 * h3

/-- The factors removed from the numerator F_D(x + iπc) F_D(x - iπc) of e^{h_j}, where F_l(x) = 𝒯_l(x + iφ_l). -/
def numR (α : ℝ) (k j : ℕ) (x₀ x lam : ℂ) : ℂ :=
  cutF α k (dimD α j) (phD α j) x₀ (x + (π * (row α j).c : ℝ) * Complex.I) lam *
    cutF α k (dimD α j) (phD α j) x₀ (x - (π * (row α j).c : ℝ) * Complex.I) lam

/-- The factors removed from the denominator F_v(x + iπd) F_v(x - iπd) of e^{h_j}, and of e^{l_j} for j < J_*. -/
def denR (α : ℝ) (k j : ℕ) (x₀ x lam : ℂ) : ℂ :=
  cutF α k (row α j).v (phV α j) x₀ (x + (π * (row α j).d : ℝ) * Complex.I) lam *
    cutF α k (row α j).v (phV α j) x₀ (x - (π * (row α j).d : ℝ) * Complex.I) lam

/-- The factors removed from the numerator of e^{l_j}: F_u(x) F_{D+v}(x) for j < J_*, and F_u(x) in the terminal row.
The phase of the length D + v is φ_D + φ_v - π, see `next_phase`. -/
def numB (α : ℝ) (N : ℕ∞) (k j : ℕ) (x₀ x lam : ℂ) : ℂ :=
  if (j:ℕ∞) < N then
    cutF α k (row α j).u (phU α j) x₀ x lam * cutF α k (dimD α j + (row α j).v) (phD α j + phV α j - π) x₀ x lam
  else cutF α k (row α j).u (phU α j) x₀ x lam

/-- The factors removed from the denominator of e^{l_j}: that of e^{h_j} for j < J_*, and F_v(x) in the terminal row. -/
def denB (α : ℝ) (N : ℕ∞) (k j : ℕ) (x₀ x lam : ℂ) : ℂ :=
  if (j:ℕ∞) < N then denR α k j x₀ x lam else cutF α k (row α j).v (phV α j) x₀ x lam

/-- The length D_j + v_j is that of row j + 1, with the same phase. -/
theorem next_phase (h0 : α ≤ 1/2) {j : ℕ} (h1 : 1 ≤ j) :
    dimD α (j+1) = dimD α j + (row α j).v ∧ phD α (j+1) = phD α j + phV α j - π := by
  refine ⟨next_length α h1, ?_⟩
  unfold phD phU phV tU
  rw [row_succ h0]
  by_cases hs : (row α j).d < (row α j).c
  · rw [Step.next_sw _ hs]; simp only [Step.d]; push_cast; ring
  · rw [Step.next_not _ hs]; simp only [Step.d]; push_cast; ring

/-- The factors that remain in the denominator of e^{h_j} after equal factors are cancelled.  For j ≤ k they are those
of P_u at the phases π - φ_u ± πd_k, and later in the run those of P_{u_k} at π - φ_{u_k} ± πd_j. -/
def restR (α : ℝ) (k j : ℕ) (z lam : ℂ) : ℂ :=
  if j ≤ k then
    sites α z lam (row α j).u (π - phU α j + π * (row α k).d) * sites α z lam (row α j).u (π - phU α j - π * (row α k).d)
  else if SameRun α k j then
    sites α z lam (row α k).u (π - phU α k + π * (row α j).d) * sites α z lam (row α k).u (π - phU α k - π * (row α j).d)
  else 1

/-- The factors that remain in the denominator of e^{l_j}: those of e^{h_j} for j < J_*, and one of the two equal factors
in the terminal row. -/
def restB (α : ℝ) (N : ℕ∞) (k j : ℕ) (z lam : ℂ) : ℂ :=
  if (j:ℕ∞) < N then restR α k j z lam
  else if j ≤ k ∨ SameRun α k j then sites α z lam (row α k).u (π - phU α k) else 1

/-- The factors that remain in the numerator of e^{l_j}: those of P_{v_k} for j = k and those of P_{u_k} in the first row of
the next run. -/
def restN (α : ℝ) (k j : ℕ) (z lam : ℂ) : ℂ :=
  if j = k then sites α z lam (row α k).v (π - phV α k)
  else if NextRun α k j then sites α z lam (row α k).u (π - phU α k) else 1

theorem cutF_add (k l : ℕ) (φ β : ℝ) (x₀ x lam : ℂ) :
    cutF α k l φ x₀ (x + β * Complex.I) lam = sites α (x₀ - x) lam (dimD α k - l) (phD α k - φ - β) := by
  unfold cutF Column.rem sites
  rw [show x₀ + phD α k * Complex.I - (x + β * Complex.I + φ * Complex.I) =
    x₀ - x + ((phD α k - φ - β : ℝ) : ℂ) * Complex.I by push_cast; ring]

theorem cutF_sub (k l : ℕ) (φ β : ℝ) (x₀ x lam : ℂ) :
    cutF α k l φ x₀ (x - β * Complex.I) lam = sites α (x₀ - x) lam (dimD α k - l) (phD α k - φ + β) := by
  unfold cutF Column.rem sites
  rw [show x₀ + phD α k * Complex.I - (x - β * Complex.I + φ * Complex.I) =
    x₀ - x + ((phD α k - φ + β : ℝ) : ℂ) * Complex.I by push_cast; ring]

theorem cutF_eq (k l : ℕ) (φ : ℝ) (x₀ x lam : ℂ) :
    cutF α k l φ x₀ x lam = sites α (x₀ - x) lam (dimD α k - l) (phD α k - φ) := by
  unfold cutF Column.rem sites
  rw [show x₀ + phD α k * Complex.I - (x + φ * Complex.I) = x₀ - x + ((phD α k - φ : ℝ) : ℂ) * Complex.I by push_cast; ring]

theorem numR_eq (k j : ℕ) (x₀ x lam : ℂ) : numR α k j x₀ x lam =
    sites α (x₀-x) lam (dimD α k - dimD α j) (phD α k - phD α j + π * (row α j).c) *
      sites α (x₀-x) lam (dimD α k - dimD α j) (phD α k - phD α j - π * (row α j).c) := by
  unfold numR; rw [cutF_add, cutF_sub, mul_comm]

theorem denR_eq (k j : ℕ) (x₀ x lam : ℂ) : denR α k j x₀ x lam =
    sites α (x₀-x) lam (dimD α k - (row α j).v) (phD α k - phV α j + π * (row α j).d) *
      sites α (x₀-x) lam (dimD α k - (row α j).v) (phD α k - phV α j - π * (row α j).d) := by
  unfold denR; rw [cutF_add, cutF_sub, mul_comm]

section cancel
variable (z lam : ℂ)

/-- The numerator of e^{h_j} for D_k = D_j + m, with the phases relative to φ_{D_k} - φ_u. -/
theorem num_phase (k j m : ℕ) :
    sites α z lam m (phD α k - phD α j + π * (row α j).c) * sites α z lam m (phD α k - phD α j - π * (row α j).c) =
      sites α z lam m (phD α k - phU α j + (row α j).v * (π*α)) * sites α z lam m (phD α k - phU α j - (row α j).v * (π*α)) := by
  obtain ⟨⟨⟨m1, a1⟩, a2⟩, -, -⟩ := phase_shift α j
  rw [← sites_sg α z lam (sg_cases α j)]
  exact congrArg₂ (· * ·) (congrArg (sites α z lam m) (by linear_combination -a2))
    (sites_mod α z lam (-m1) (by push_cast; linear_combination -a1))

/-- For j ≤ k only the factors of P_u at the phases π - φ_u ± πd_k remain in the denominator. -/
theorem cancel_le {k j m : ℕ} (hm : dimD α k = dimD α j + m) :
    sites α z lam m (phD α k - phD α j + π * (row α j).c) * sites α z lam m (phD α k - phD α j - π * (row α j).c) *
        (sites α z lam (row α j).u (π - phU α j + π * (row α k).d) * sites α z lam (row α j).u (π - phU α j - π * (row α k).d)) =
      sites α z lam ((row α j).u + m) (phD α k - phV α j + π * (row α j).d) *
        sites α z lam ((row α j).u + m) (phD α k - phV α j - π * (row α j).d) := by
  obtain ⟨-, ⟨⟨m3, a3⟩, ⟨m4, a4⟩⟩, -⟩ := phase_shift α j
  obtain ⟨-, -, a5, ⟨m6, a6⟩⟩ := phase_shift α k
  have hD : (dimD α j : ℝ) = (row α j).u + (row α j).v := by unfold dimD; push_cast; ring
  have hK : (dimD α k : ℝ) = (row α j).u + (row α j).v + m := by rw [hm]; push_cast; rw [hD]
  rw [hD] at a3 a4
  rw [hK] at a5 a6
  rw [num_phase, ← sites_sg α z lam (sg_cases α j) ((row α j).u + m), ← sites_sg α z lam (sg_cases α k) (row α j).u]
  -- the phases relative to φ_{D_k} - φ_u
  have e1 : sites α z lam (row α j).u (π - phU α j + (row α k).σ * (π * (row α k).d)) =
      sites α z lam (row α j).u (phD α k - phU α j - ((row α j).u + (row α j).v + m) * (π*α)) :=
    sites_mod α z lam (-m6) (by push_cast; linear_combination -a6)
  have e2 : sites α z lam (row α j).u (π - phU α j - (row α k).σ * (π * (row α k).d)) =
      sites α z lam (row α j).u (phD α k - phU α j + ((row α j).u + (row α j).v + m) * (π*α)) :=
    congrArg (sites α z lam (row α j).u) (by linear_combination -a5)
  have e3 : sites α z lam ((row α j).u + m) (phD α k - phV α j + (row α j).σ * (π * (row α j).d)) =
      sites α z lam (m + (row α j).u) (phD α k - phU α j - ((row α j).u + (row α j).v) * (π*α)) := by
    rw [add_comm (row α j).u m]
    exact sites_mod α z lam (-m3) (by push_cast; linear_combination -a3)
  have e4 : sites α z lam ((row α j).u + m) (phD α k - phV α j - (row α j).σ * (π * (row α j).d)) =
      sites α z lam ((row α j).u + m) (phD α k - phU α j + ((row α j).u + (row α j).v) * (π*α)) :=
    sites_mod α z lam (-m4) (by push_cast; linear_combination -a4)
  rw [e1, e2, e3, e4, sites_add, sites_add]
  rw [show phD α k - phU α j - ((row α j).u + (row α j).v) * (π*α) + (row α j).u * (π*α) =
      phD α k - phU α j - (row α j).v * (π*α) by ring,
    show phD α k - phU α j - ((row α j).u + (row α j).v) * (π*α) - m * (π*α) =
      phD α k - phU α j - ((row α j).u + (row α j).v + m) * (π*α) by ring,
    show phD α k - phU α j + ((row α j).u + (row α j).v) * (π*α) + m * (π*α) =
      phD α k - phU α j + ((row α j).u + (row α j).v + m) * (π*α) by ring,
    show phD α k - phU α j + ((row α j).u + (row α j).v) * (π*α) - (row α j).u * (π*α) =
      phD α k - phU α j + (row α j).v * (π*α) by ring]
  ring

/-- For j < k, that is D_k = D_j + v_j + m, the numerator of e^{l_j} has the same factors as that of e^{h_j}. -/
theorem cancel_lt (k j m : ℕ) :
    sites α z lam ((row α j).v + ((row α j).v + m)) (phD α k - phU α j) *
        sites α z lam m (phD α k - (phD α j + phV α j - π)) =
      sites α z lam ((row α j).v + m) (phD α k - phD α j + π * (row α j).c) *
        sites α z lam ((row α j).v + m) (phD α k - phD α j - π * (row α j).c) := by
  obtain ⟨-, ⟨n, hn⟩, -⟩ := phases_int α j
  have e1 : sites α z lam m (phD α k - (phD α j + phV α j - π)) = sites α z lam m (phD α k - phU α j) :=
    sites_mod α z lam (1-n) (by rw [show phD α j = phU α j + phV α j - π from rfl]; push_cast; linear_combination (-2) * hn)
  have e2 : sites α z lam ((row α j).v + ((row α j).v + m)) (phD α k - phU α j) =
      sites α z lam (row α j).v (phD α k - phU α j + (row α j).v * (π*α) + m * (π*α)) *
        sites α z lam ((row α j).v + m) (phD α k - phU α j - (row α j).v * (π*α)) := by
    rw [sites_add, show phD α k - phU α j + (((row α j).v + m : ℕ) : ℝ) * (π*α) =
      phD α k - phU α j + (row α j).v * (π*α) + m * (π*α) by push_cast; ring]
  have e3 : sites α z lam ((row α j).v + m) (phD α k - phU α j + (row α j).v * (π*α)) =
      sites α z lam (row α j).v (phD α k - phU α j + (row α j).v * (π*α) + m * (π*α)) *
        sites α z lam m (phD α k - phU α j) := by
    rw [sites_add, add_sub_cancel_right]
  rw [num_phase, e1, e2, e3]
  ring

/-- φ_{D_k} - φ_{v_k} ≡ π - φ_{u_k} and φ_{D_k} - φ_{u_k} ≡ π - φ_{v_k}. -/
theorem rest_phase (k n : ℕ) (β : ℝ) :
    sites α z lam n (phD α k - phV α k + β) = sites α z lam n (π - phU α k + β) ∧
      sites α z lam n (phD α k - phU α k + β) = sites α z lam n (π - phV α k + β) := by
  obtain ⟨⟨m1, h1⟩, ⟨m2, h2⟩, -⟩ := phases_int α k
  have e : phD α k = phU α k + phV α k - π := rfl
  exact ⟨sites_mod α z lam (m1-1) (by rw [e]; push_cast; linear_combination 2 * h1),
    sites_mod α z lam (m2-1) (by rw [e]; push_cast; linear_combination 2 * h2)⟩

end cancel

/-- Cancellation in e^{h_j}: the factors removed from the denominator are those of the numerator and the remaining ones. -/
theorem cancel_R (hL : IsLen α N) {k j : ℕ} (hk : 1 ≤ k) (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (x₀ x lam : ℂ) :
    numR α k j x₀ x lam * restR α k j (x₀ - x) lam = denR α k j x₀ x lam := by
  have hDk : dimD α k = (row α k).u + (row α k).v := rfl
  have hDj : dimD α j = (row α j).u + (row α j).v := rfl
  rw [numR_eq, denR_eq]
  unfold restR
  by_cases hjk : j ≤ k
  · obtain ⟨m, hm⟩ : ∃ m, dimD α k = dimD α j + m := ⟨dimD α k - dimD α j, by have := dimD_mono (α := α) h1 hjk; omega⟩
    rw [ite_eq_left hjk, show dimD α k - dimD α j = m by omega, show dimD α k - (row α j).v = (row α j).u + m by omega]
    exact cancel_le _ lam hm
  · obtain ⟨i1, i2, i3⟩ := row_after hL hk (not_le.1 hjk) h2
    rw [ite_eq_right hjk]
    by_cases hR : SameRun α k j
    · obtain ⟨b1, b2, b3, b4⟩ := i1 hR
      have e : phV α j = phV α k := by unfold phV; rw [b1, b2, b3]
      rw [ite_eq_left hR, show dimD α k - dimD α j = 0 by omega, show dimD α k - (row α j).v = (row α k).u by omega,
        sites_zero, sites_zero, one_mul, one_mul, e, (rest_phase _ lam k (row α k).u (π * (row α j).d)).1]
      have h3 := (rest_phase (α := α) (x₀ - x) lam k (row α k).u (-(π * (row α j).d))).1
      rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h3
      rw [h3]
    · have hb : dimD α k ≤ (row α j).v := by
        by_cases hX : NextRun α k j
        · exact (i2 hX).2.2.2
        · exact (i3 hR hX).2
      rw [ite_eq_right hR, show dimD α k - dimD α j = 0 by omega, show dimD α k - (row α j).v = 0 by omega]
      simp only [sites_zero, mul_one]

/-- The phase φ_u of the first row of the next run is φ_{v_k}. -/
theorem phU_next (hL : IsLen α N) {k j : ℕ} (hk : 1 ≤ k) (h2 : (j:ℕ∞) ≤ N) (hX : NextRun α k j) : phU α j = phV α k := by
  obtain ⟨b1, b2, b3, -⟩ := (row_after hL hk hX.1 h2).2.1 hX
  unfold phU tU phV
  rw [b1, b2, b3]; ring

/-- Cancellation in e^{l_j}, for ordinary rows and for the terminal row. -/
theorem cancel_B (hL : IsLen α N) {k j : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ N) (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (x₀ x lam : ℂ) :
    numB α N k j x₀ x lam * restB α N k j (x₀ - x) lam = denB α N k j x₀ x lam * restN α k j (x₀ - x) lam := by
  have hDk : dimD α k = (row α k).u + (row α k).v := rfl
  have hDj : dimD α j = (row α j).u + (row α j).v := rfl
  have r1 := fun n => (rest_phase (α := α) (x₀ - x) lam k n 0).1
  have r2 := fun n => (rest_phase (α := α) (x₀ - x) lam k n 0).2
  simp only [add_zero] at r1 r2
  unfold numB restB denB
  by_cases hN : (j:ℕ∞) < N
  · rw [ite_eq_left hN, ite_eq_left hN, ite_eq_left hN, ← cancel_R hL hk h1 h2, cutF_eq, cutF_eq]
    suffices h : sites α (x₀ - x) lam (dimD α k - (row α j).u) (phD α k - phU α j) *
        sites α (x₀ - x) lam (dimD α k - (dimD α j + (row α j).v)) (phD α k - (phD α j + phV α j - π)) =
          numR α k j x₀ x lam * restN α k j (x₀ - x) lam by rw [h]; ring
    rw [numR_eq]
    unfold restN
    rcases lt_trichotomy j k with hjk | rfl | hjk
    · obtain ⟨m, hm⟩ : ∃ m, dimD α k = dimD α j + (row α j).v + m :=
        ⟨dimD α k - (dimD α j + (row α j).v), by have := dimD_lt (α := α) h1 hjk; omega⟩
      rw [ite_eq_right hjk.ne, ite_eq_right (fun h3 : NextRun α k j => absurd h3.1 (by omega)), mul_one,
        show dimD α k - (row α j).u = (row α j).v + ((row α j).v + m) by omega,
        show dimD α k - (dimD α j + (row α j).v) = m by omega, show dimD α k - dimD α j = (row α j).v + m by omega]
      exact cancel_lt _ lam k j m
    · rw [ite_eq_left rfl, show dimD α j - (row α j).u = (row α j).v by omega,
        show dimD α j - (dimD α j + (row α j).v) = 0 by omega, Nat.sub_self, sites_zero, sites_zero, sites_zero, r2]
      ring
    · obtain ⟨i1, i2, i3⟩ := row_after hL hk hjk h2
      rw [ite_eq_right hjk.ne']
      by_cases hR : SameRun α k j
      · obtain ⟨-, -, -, b4⟩ := i1 hR
        rw [ite_eq_right (not_next_of_same hR), show dimD α k - (row α j).u = 0 by omega,
          show dimD α k - (dimD α j + (row α j).v) = 0 by omega, show dimD α k - dimD α j = 0 by omega]
        simp only [sites_zero, mul_one]
      · by_cases hX : NextRun α k j
        · obtain ⟨b1, -, -, b4⟩ := i2 hX
          rw [ite_eq_left hX, show dimD α k - (row α j).u = (row α k).u by omega,
            show dimD α k - (dimD α j + (row α j).v) = 0 by omega, show dimD α k - dimD α j = 0 by omega,
            phU_next hL hk h2 hX, r1]
          simp only [sites_zero, mul_one, one_mul]
        · obtain ⟨b1, b2⟩ := i3 hR hX
          rw [ite_eq_right hX, show dimD α k - (row α j).u = 0 by omega,
            show dimD α k - (dimD α j + (row α j).v) = 0 by omega, show dimD α k - dimD α j = 0 by omega]
          simp only [sites_zero, mul_one]
  · rw [ite_eq_right hN, ite_eq_right hN, ite_eq_right hN, cutF_eq, cutF_eq]
    unfold restN
    have hkj : k ≤ j := by
      have : (k:ℕ∞) ≤ j := hk2.trans (not_lt.1 hN)
      exact_mod_cast this
    rcases Nat.eq_or_lt_of_le hkj with rfl | hjk
    · rw [ite_eq_left (Or.inl le_rfl), ite_eq_left rfl, show dimD α k - (row α k).u = (row α k).v by omega,
        show dimD α k - (row α k).v = (row α k).u by omega, r1, r2]
      ring
    · obtain ⟨i1, i2, i3⟩ := row_after hL hk hjk h2
      rw [ite_eq_right hjk.ne']
      by_cases hR : SameRun α k j
      · obtain ⟨b1, b2, b3, b4⟩ := i1 hR
        have e : phV α j = phV α k := by unfold phV; rw [b1, b2, b3]
        rw [ite_eq_left (Or.inr hR), ite_eq_right (not_next_of_same hR), show dimD α k - (row α j).u = 0 by omega,
          show dimD α k - (row α j).v = (row α k).u by omega, e, r1, sites_zero]
        ring
      · have hO : ¬ (j ≤ k ∨ SameRun α k j) := by rintro (h3 | h3); exacts [absurd h3 (by omega), hR h3]
        rw [ite_eq_right hO]
        by_cases hX : NextRun α k j
        · obtain ⟨b1, -, -, b4⟩ := i2 hX
          rw [ite_eq_left hX, show dimD α k - (row α j).u = (row α k).u by omega,
            show dimD α k - (row α j).v = 0 by omega, phU_next hL hk h2 hX, r1, sites_zero]
          ring
        · obtain ⟨b1, b2⟩ := i3 hR hX
          rw [ite_eq_right hX, show dimD α k - (row α j).u = 0 by omega, show dimD α k - (row α j).v = 0 by omega]
          simp only [sites_zero, mul_one]

/-! ### The multiplicities as Laurent polynomials

X stands for the shift by η, P_n = (X^n - X⁻ⁿ)/(X - X⁻¹) for n ≥ 1 and P_n^+ = 0 for n ≤ 0, which is the truncated
subtraction of the lengths.  The product `sites` of length n has the multiplicities P_n on each site. -/

section Mult
variable {F : Type*} [Field F]

/-- D ≤ K: (X^v + X^{-v}) P_{K-D} - (X^D + X^{-D}) P_{K-v} = -(X^K + X^{-K}) P_u. -/
theorem mult_row_le {X : F} (h0 : X ≠ 0) (h : X - X⁻¹ ≠ 0) {u v K : ℕ} (hK : u + v ≤ K) :
    (X ^ v + X⁻¹ ^ v) * Pl X (K - (u + v)) - (X ^ (u+v) + X⁻¹ ^ (u+v)) * Pl X (K - v) =
      -((X ^ K + X⁻¹ ^ K) * Pl X u) := by
  obtain ⟨m, rfl⟩ : ∃ m, K = u + v + m := ⟨K - (u+v), by omega⟩
  rw [show u + v + m - (u + v) = m by omega, show u + v + m - v = u + m by omega]
  refine mul_right_cancel₀ h ?_
  have e1 := Pl_mul h m
  have e2 := Pl_mul h (u + m)
  have e3 := Pl_mul h u
  calc _ = (X ^ v + X⁻¹ ^ v) * (Pl X m * (X - X⁻¹)) - (X ^ (u+v) + X⁻¹ ^ (u+v)) * (Pl X (u+m) * (X - X⁻¹)) := by ring
    _ = -((X ^ (u+v+m) + X⁻¹ ^ (u+v+m)) * (Pl X u * (X - X⁻¹))) := by
      rw [e1, e2, e3]
      have hx : X * X⁻¹ = 1 := mul_inv_cancel₀ h0
      have h2 : X ^ u * X⁻¹ ^ u = 1 := by rw [← mul_pow, hx, one_pow]
      generalize X⁻¹ = Y at h2 ⊢
      simp only [pow_add]
      generalize X ^ u = p at h2 ⊢
      generalize Y ^ u = p' at h2 ⊢
      generalize X ^ v = q
      generalize Y ^ v = q'
      generalize X ^ m = r
      generalize Y ^ m = r'
      linear_combination (-(q*r) + q*r' - q'*r + q'*r') * h2
    _ = _ := by ring

/-- D + v ≤ K: P_{K-u} + P_{K-D-v} = (X^v + X^{-v}) P_{K-D}. -/
theorem mult_row_lt {X : F} (h0 : X ≠ 0) (h : X - X⁻¹ ≠ 0) {u v K : ℕ} (hK : u + v + v ≤ K) :
    Pl X (K - u) + Pl X (K - (u + v + v)) = (X ^ v + X⁻¹ ^ v) * Pl X (K - (u + v)) := by
  obtain ⟨m, rfl⟩ : ∃ m, K = u + v + v + m := ⟨K - (u+v+v), by omega⟩
  rw [show u + v + v + m - u = v + v + m by omega, show u + v + v + m - (u + v + v) = m by omega,
    show u + v + v + m - (u + v) = v + m by omega]
  refine mul_right_cancel₀ h ?_
  rw [add_mul, mul_assoc, Pl_mul h, Pl_mul h, Pl_mul h]
  have hx : X * X⁻¹ = 1 := mul_inv_cancel₀ h0
  have h2 : X ^ v * X⁻¹ ^ v = 1 := by rw [← mul_pow, hx, one_pow]
  generalize X⁻¹ = Y at h2 ⊢
  simp only [pow_add]
  generalize X ^ v = q at h2 ⊢
  generalize Y ^ v = q' at h2 ⊢
  generalize X ^ m = r
  generalize Y ^ m = r'
  linear_combination (r' - r) * h2

/-- The multiplicities (X^v + X^{-v}) P^+_{D_k-D} - (X^D + X^{-D}) P^+_{D_k-v} of R_j, for all rows. -/
theorem mult_R_row (hL : IsLen α N) {k j : ℕ} (hk : 1 ≤ k) (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) {X : F} (h0 : X ≠ 0)
    (h : X - X⁻¹ ≠ 0) :
    (X ^ (row α j).v + X⁻¹ ^ (row α j).v) * Pl X (dimD α k - dimD α j) -
        (X ^ dimD α j + X⁻¹ ^ dimD α j) * Pl X (dimD α k - (row α j).v) =
      if j ≤ k then -((X ^ dimD α k + X⁻¹ ^ dimD α k) * Pl X (row α j).u)
      else if SameRun α k j then -((X ^ dimD α j + X⁻¹ ^ dimD α j) * Pl X (row α k).u) else 0 := by
  have hDk : dimD α k = (row α k).u + (row α k).v := rfl
  have hDj : dimD α j = (row α j).u + (row α j).v := rfl
  by_cases hjk : j ≤ k
  · rw [ite_eq_left hjk]
    exact mult_row_le h0 h (dimD_mono h1 hjk)
  · obtain ⟨i1, i2, i3⟩ := row_after hL hk (not_le.1 hjk) h2
    rw [ite_eq_right hjk]
    by_cases hR : SameRun α k j
    · obtain ⟨b1, -, -, b4⟩ := i1 hR
      rw [ite_eq_left hR, show dimD α k - dimD α j = 0 by omega, show dimD α k - (row α j).v = (row α k).u by omega, Pl_zero]
      ring
    · have hb : dimD α k ≤ (row α j).v := by
        by_cases hX : NextRun α k j
        · exact (i2 hX).2.2.2
        · exact (i3 hR hX).2
      rw [ite_eq_right hR, show dimD α k - dimD α j = 0 by omega, show dimD α k - (row α j).v = 0 by omega, Pl_zero]
      ring

/-- The first term P^+_{D_k-u} + P^+_{D_k-D-v} in the ordinary rows of B_j: it exceeds that of R_j by P_{v_k} for j = k and
by P_{u_k} in the first row of the next run. -/
theorem mult_B_row (hL : IsLen α N) {k j : ℕ} (hk : 1 ≤ k) (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) {X : F} (h0 : X ≠ 0)
    (h : X - X⁻¹ ≠ 0) :
    Pl X (dimD α k - (row α j).u) + Pl X (dimD α k - (dimD α j + (row α j).v)) =
      (X ^ (row α j).v + X⁻¹ ^ (row α j).v) * Pl X (dimD α k - dimD α j) +
        (if j = k then Pl X (row α k).v else 0) + if NextRun α k j then Pl X (row α k).u else 0 := by
  have hDk : dimD α k = (row α k).u + (row α k).v := rfl
  have hDj : dimD α j = (row α j).u + (row α j).v := rfl
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · rw [ite_eq_right hjk.ne, ite_eq_right (fun h3 : NextRun α k j => absurd h3.1 (by omega)), add_zero, add_zero]
    exact mult_row_lt h0 h (dimD_lt h1 hjk)
  · rw [ite_eq_left rfl, ite_eq_right (fun h3 : NextRun α j j => absurd h3.1 (lt_irrefl _)),
      show dimD α j - (row α j).u = (row α j).v by omega, show dimD α j - (dimD α j + (row α j).v) = 0 by omega,
      Nat.sub_self, Pl_zero]
    ring
  · obtain ⟨i1, i2, i3⟩ := row_after hL hk hjk h2
    rw [ite_eq_right hjk.ne']
    by_cases hX : NextRun α k j
    · obtain ⟨b1, -, -, b4⟩ := i2 hX
      rw [ite_eq_left hX, show dimD α k - (row α j).u = (row α k).u by omega,
        show dimD α k - (dimD α j + (row α j).v) = 0 by omega, show dimD α k - dimD α j = 0 by omega, Pl_zero]
      ring
    · have hb : dimD α k ≤ (row α j).u := by
        by_cases hR : SameRun α k j
        · exact (i1 hR).2.2.2
        · exact (i3 hR hX).1
      rw [ite_eq_right hX, show dimD α k - (row α j).u = 0 by omega,
        show dimD α k - (dimD α j + (row α j).v) = 0 by omega, show dimD α k - dimD α j = 0 by omega, Pl_zero]
      ring

/-- The two multiplicities P^+_{D_k-u} and P^+_{D_k-v} of B_j in the terminal row, which belong to the phases φ_u and φ_v. -/
theorem mult_B_end (hL : IsLen α N) {k j : ℕ} (hk : 1 ≤ k) (hkj : k ≤ j) (h2 : (j:ℕ∞) = N) (X : F) :
    Pl X (dimD α k - (row α j).u) = (if j = k then Pl X (row α k).v else 0) + (if NextRun α k j then Pl X (row α k).u else 0) ∧
      Pl X (dimD α k - (row α j).v) = if j ≤ k ∨ SameRun α k j then Pl X (row α k).u else 0 := by
  have hDk : dimD α k = (row α k).u + (row α k).v := rfl
  rcases Nat.eq_or_lt_of_le hkj with rfl | hjk
  · rw [ite_eq_left rfl, ite_eq_right (fun h3 : NextRun α k k => absurd h3.1 (lt_irrefl _)), ite_eq_left (Or.inl le_rfl),
      show dimD α k - (row α k).u = (row α k).v by omega, show dimD α k - (row α k).v = (row α k).u by omega]
    exact ⟨(add_zero _).symm, rfl⟩
  · obtain ⟨i1, i2, i3⟩ := row_after hL hk hjk h2.le
    rw [ite_eq_right hjk.ne', zero_add]
    by_cases hR : SameRun α k j
    · obtain ⟨b1, -, -, b4⟩ := i1 hR
      rw [ite_eq_right (not_next_of_same hR), ite_eq_left (Or.inr hR), show dimD α k - (row α j).u = 0 by omega,
        show dimD α k - (row α j).v = (row α k).u by omega, Pl_zero]
      exact ⟨rfl, rfl⟩
    · have hO : ¬ (j ≤ k ∨ SameRun α k j) := by rintro (h3 | h3); exacts [absurd h3 (by omega), hR h3]
      rw [ite_eq_right hO]
      by_cases hX : NextRun α k j
      · obtain ⟨b1, -, -, b4⟩ := i2 hX
        rw [ite_eq_left hX, show dimD α k - (row α j).u = (row α k).u by omega,
          show dimD α k - (row α j).v = 0 by omega, Pl_zero]
        exact ⟨rfl, rfl⟩
      · obtain ⟨b1, b2⟩ := i3 hR hX
        rw [ite_eq_right hX, show dimD α k - (row α j).u = 0 by omega, show dimD α k - (row α j).v = 0 by omega, Pl_zero]
        exact ⟨rfl, rfl⟩

end Mult

/-! ### Separation of the remaining edge angles -/

/-- An odd integer plus y has modulus at least 1 - |y|. -/
theorem odd_add_ge (q : ℤ) (y : ℝ) : 1 - |y| ≤ |1 + 2 * (q:ℝ) + y| := by
  have h1 : (1:ℝ) ≤ |1 + 2 * (q:ℝ)| := by
    have h : (1:ℤ) ≤ |1 + 2 * q| := Int.one_le_abs (by omega)
    exact_mod_cast h
  have h2 := abs_sub_abs_le_abs_sub (1 + 2 * (q:ℝ)) (-y)
  rw [abs_neg, sub_neg_eq_add] at h2
  linarith

/-- The edge angles of P_u at the phase π - φ_u + πt are at distance at least π(A_j - |t|) from 2πℤ. -/
theorem sep_U {J : ℕ} (h : Adm α J) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) (t : ℝ) {i : ℕ} (hi : i ≤ (row α j).u) (m : ℤ) :
    π * ((row α j).A - |t|) ≤ |π - phU α j + π * t + (((row α j).u : ℝ) - 2 * i) * (π*α) - 2 * π * m| := by
  have hA := h.arc j h1 h2
  have hI := h.inv j h2
  obtain ⟨l, hl⟩ : ∃ l, (row α j).u = i + l := ⟨(row α j).u - i, by omega⟩
  obtain ⟨n, hn⟩ := hA.Xrep l (by omega)
  have hX : |(XY α j).1 l| ≤ 1 - (row α j).A := by
    have hc := hI.c_pos
    have hA1 := hI.A_le
    rcases Nat.eq_zero_or_pos l with rfl | h3
    · rw [hA.X0, abs_of_nonneg (by linarith)]
    · rcases Nat.lt_or_eq_of_le (show l ≤ (row α j).u by omega) with h4 | h4
      · exact (hA.Xin l h3 h4).trans (by linarith)
      · rw [h4, hA.Xu, abs_neg, abs_of_nonneg (by linarith)]
  have hσ : |(row α j).σ| = 1 := by rcases sg_cases α j with h3 | h3 <;> rw [h3] <;> simp
  have hu : ((row α j).u : ℝ) = i + l := by rw [hl]; push_cast; ring
  have e : π - phU α j + π * t + (((row α j).u : ℝ) - 2 * i) * (π*α) - 2 * π * m =
      π * (1 + 2 * ((n - m : ℤ) : ℝ) + (t - (row α j).σ * (XY α j).1 l)) := by
    unfold phU tU
    rw [hu]
    push_cast
    linear_combination π * hn
  rw [e, abs_mul, abs_of_pos Real.pi_pos]
  refine mul_le_mul_of_nonneg_left ((?_ : _ ≤ _).trans (odd_add_ge _ _)) Real.pi_pos.le
  have h5 := abs_sub t ((row α j).σ * (XY α j).1 l)
  rw [abs_mul, hσ, one_mul] at h5
  linarith

/-- The edge angles of P_v at the phase π - φ_v are at distance at least πc_j from 2πℤ. -/
theorem sep_V {J : ℕ} (h : Adm α J) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) {i : ℕ} (hi : i ≤ (row α j).v) (m : ℤ) :
    π * (row α j).c ≤ |π - phV α j + (((row α j).v : ℝ) - 2 * i) * (π*α) - 2 * π * m| := by
  have hA := h.arc j h1 h2
  have hI := h.inv j h2
  obtain ⟨l, hl⟩ : ∃ l, (row α j).v = i + l := ⟨(row α j).v - i, by omega⟩
  obtain ⟨n, hn⟩ := hA.Yrep l (by omega)
  have hY : |(XY α j).2 l| ≤ 1 - (row α j).c := by
    have hc := hI.c_pos
    have hA1 := hI.A_le
    have hcA := hI.c_le
    rcases Nat.eq_zero_or_pos l with rfl | h3
    · rw [hA.Y0, abs_of_nonneg (by linarith)]
    · rcases Nat.lt_or_eq_of_le (show l ≤ (row α j).v by omega) with h4 | h4
      · exact (hA.Yin l h3 h4).trans (by linarith)
      · rw [h4, hA.Yv, abs_neg, abs_of_nonneg (by linarith)]
  have hσ : |(row α j).σ| = 1 := by rcases sg_cases α j with h3 | h3 <;> rw [h3] <;> simp
  have hv : ((row α j).v : ℝ) = i + l := by rw [hl]; push_cast; ring
  have e : π - phV α j + (((row α j).v : ℝ) - 2 * i) * (π*α) - 2 * π * m =
      π * (1 + 2 * ((n - m : ℤ) : ℝ) + (row α j).σ * (XY α j).2 l) := by
    unfold phV
    rw [hv]
    push_cast
    linear_combination π * hn
  rw [e, abs_mul, abs_of_pos Real.pi_pos]
  refine mul_le_mul_of_nonneg_left ((?_ : _ ≤ _).trans (odd_add_ge _ _)) Real.pi_pos.le
  rw [abs_mul, hσ, one_mul]
  linarith

/-- 0 ≤ d_k < A_j < 1, c_k > 0 and c_j < 1 for j ≤ k.  So the bound π(A_j - d_k) of the separation is positive for j ≤ k, and
with j and k interchanged π(A_k - d_j) > 0 for j ≥ k. -/
theorem sep_pos (hL : IsLen α N) {k j : ℕ} (h1 : 1 ≤ j) (hjk : j ≤ k) (hk2 : (k:ℕ∞) ≤ N) :
    0 ≤ (row α k).d ∧ (row α k).d < (row α j).A ∧ (row α j).A < 1 ∧ 0 < (row α k).c ∧ (row α j).c < 1 := by
  have hA := hL.adm (h1.trans hjk) hk2
  have hI := hA.inv k le_rfl
  have hIj := hA.inv j hjk
  have h3 := A_anti hA hjk le_rfl
  have h4 := A_anti hA h1 hjk
  have h5 : (row α 1).A = 1 - α := rfl
  have h6 : (row α k).d = (row α k).A - (row α k).c := rfl
  have h7 := hI.c_pos
  have h8 := hL.pos
  have h9 := hIj.c_le
  exact ⟨hI.d_nonneg, by linarith, by linarith, h7, by linarith⟩

/-- The zeros of φ(w) = sinh(w/2) are 2πiℤ. -/
theorem phiH_zero {w : ℂ} (h : Raw.phiH w = 0) : ∃ m : ℤ, w.re = 0 ∧ w.im = 2 * π * m := by
  unfold Raw.phiH at h
  have h3 : Complex.sin (w / 2 * Complex.I) = 0 := by rw [Complex.sin_mul_I, h, zero_mul]
  obtain ⟨m, hm⟩ := Complex.sin_eq_zero_iff.1 h3
  have e : w = -((2 * π * m : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination (-2 * Complex.I) * hm + w * Complex.I_sq
  refine ⟨-m, ?_, ?_⟩
  · rw [e]; simp
  · rw [e]; simp

/-- The product over the edges: the angles θ + (n-2i)a, 0 ≤ i < n, on the first site and 1 ≤ i ≤ n on the second. -/
theorem sites_edges (α : ℝ) (z lam : ℂ) (n : ℕ) (θ : ℝ) : sites α z lam n θ = ∏ i ∈ Finset.range n,
    (Raw.phiH (z + ((θ + ((n:ℝ) - 2 * i) * (π*α) : ℝ) : ℂ) * Complex.I + lam/2) *
      Raw.phiH (z + ((θ + ((n:ℝ) - 2 * ((i+1 : ℕ) : ℝ)) * (π*α) : ℝ) : ℂ) * Complex.I - lam/2)) := by
  unfold sites Column.two Column.Qs
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact congrArg₂ (· * ·) (congrArg Raw.phiH (by push_cast; ring)) (congrArg Raw.phiH (by push_cast; ring))

/-- If the edge angles are at distance at least δ from 2πℤ, the product has no zero for |Im z| + |Im λ|/2 < δ. -/
theorem sites_ne {n : ℕ} {θ δ : ℝ} (hs : ∀ i ≤ n, ∀ m : ℤ, δ ≤ |θ + ((n:ℝ) - 2 * i) * (π*α) - 2 * π * m|) {z lam : ℂ}
    (hz : |z.im| + |lam.im| / 2 < δ) : sites α z lam n θ ≠ 0 := by
  rw [sites_edges]
  refine Finset.prod_ne_zero_iff.2 fun i hi => mul_ne_zero (fun h => ?_) fun h => ?_
  · obtain ⟨m, -, h2⟩ := phiH_zero h
    have h3 := hs i (Finset.mem_range.1 hi).le m
    have e : z.im + (θ + ((n:ℝ) - 2 * i) * (π*α)) + lam.im / 2 = 2 * π * m := by rw [← h2]; simp
    have h4 : θ + ((n:ℝ) - 2 * i) * (π*α) - 2 * π * m = -(z.im + lam.im / 2) := by linarith
    rw [h4, abs_neg] at h3
    have h5 := abs_add_le z.im (lam.im / 2)
    rw [abs_div, abs_two] at h5
    linarith
  · obtain ⟨m, -, h2⟩ := phiH_zero h
    have h3 := hs (i+1) (Finset.mem_range.1 hi) m
    have e : z.im + (θ + ((n:ℝ) - 2 * ((i+1 : ℕ) : ℝ)) * (π*α)) - lam.im / 2 = 2 * π * m := by rw [← h2]; simp
    have h4 : θ + ((n:ℝ) - 2 * ((i+1 : ℕ) : ℝ)) * (π*α) - 2 * π * m = -(z.im - lam.im / 2) := by linarith
    rw [h4, abs_neg] at h3
    have h5 := abs_sub z.im (lam.im / 2)
    rw [abs_div, abs_two] at h5
    linarith

/-- The product has no zero for |Re λ|/2 < |Re z|, at any phase. -/
theorem sites_ne_re {n : ℕ} {θ : ℝ} {z lam : ℂ} (hz : |lam.re| / 2 < |z.re|) : sites α z lam n θ ≠ 0 := by
  rw [sites_edges]
  refine Finset.prod_ne_zero_iff.2 fun i hi => mul_ne_zero (fun h => ?_) fun h => ?_
  · obtain ⟨m, h1, -⟩ := phiH_zero h
    have e : z.re + lam.re / 2 = 0 := by rw [← h1]; simp
    have h2 : |z.re| = |lam.re| / 2 := by rw [show z.re = -(lam.re / 2) by linarith, abs_neg, abs_div, abs_two]
    linarith
  · obtain ⟨m, h1, -⟩ := phiH_zero h
    have e : z.re - lam.re / 2 = 0 := by rw [← h1]; simp
    have h2 : |z.re| = |lam.re| / 2 := by rw [show z.re = lam.re / 2 by linarith, abs_div, abs_two]
    linarith

/-! ### The derivative in the displacement -/

/-- L_θ(x) = φ'/φ (x + iθ) = ½ coth((x + iθ)/2). -/
def Lth (θ x : ℝ) : ℂ := logDeriv Raw.phiH (x + θ * Complex.I)

theorem Lth_eq (θ x : ℝ) : Lth θ x = 1/2 * (Complex.cosh ((x + θ * Complex.I)/2) / Complex.sinh ((x + θ * Complex.I)/2)) := by
  unfold Lth; rw [Raw.dlog_H, ← div_div]; ring

theorem Lth_per (x : ℝ) : Function.Periodic (fun θ => Lth θ x) (2 * π) := by
  intro θ
  simp only [Lth_eq]
  have e : ((x:ℂ) + ((θ + 2 * π : ℝ) : ℂ) * Complex.I)/2 = (x + θ * Complex.I)/2 + π * Complex.I := by push_cast; ring
  rw [e, Complex.sinh_add_pi_mul_I, Complex.cosh_antiperiodic, neg_div_neg_eq]

theorem Lth_mod (x : ℝ) {θ θ' : ℝ} (m : ℤ) (h : θ = θ' + 2 * π * m) : Lth θ x = Lth θ' x := by
  rw [h, mul_comm (2*π)]; exact (Lth_per x).int_mul m θ'

/-- (L_{-θ} - L_θ)/(2πi) = K_y with θ = π(1 - y). -/
theorem Lth_KK {x y : ℝ} (h1 : Raw.phiH (x + (π * (1 - y) : ℝ) * Complex.I) ≠ 0)
    (h2 : Raw.phiH (x + (-(π * (1 - y)) : ℝ) * Complex.I) ≠ 0) :
    Lth (-(π * (1 - y))) x - Lth (π * (1 - y)) x = 2 * π * Complex.I * (KK y x : ℝ) := by
  have h3 := Raw.den_H (π * (1 - y)) x
  have e2 : (x:ℂ) + (-(π * (1 - y)) : ℝ) * Complex.I = x - (π * (1 - y) : ℝ) * Complex.I := by push_cast; ring
  rw [e2] at h2
  unfold Raw.phiH at h1 h2
  have h4 : Complex.sinh ((x + (π * (1 - y) : ℝ) * Complex.I)/2 - (x - (π * (1 - y) : ℝ) * Complex.I)/2) =
      Real.sin (π * y) * Complex.I := by
    have e : (x + (π * (1 - y) : ℝ) * Complex.I)/2 - (x - (π * (1 - y) : ℝ) * Complex.I)/2 =
        ((π * (1 - y) : ℝ) : ℂ) * Complex.I := by ring
    rw [e, Complex.sinh_mul_I, ← Complex.ofReal_sin, show π * (1 - y) = π - π * y by ring, Real.sin_pi_sub]
  rw [Complex.sinh_sub] at h4
  have h5 : (Real.cos (π * (1 - y)) : ℂ) = -(Real.cos (π * y) : ℂ) := by
    rw [show π * (1 - y) = π - π * y by ring, Real.cos_pi_sub]; push_cast; ring
  rw [h5, sub_neg_eq_add] at h3
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hK : ((KK y x : ℝ) : ℂ) = Real.sin (π * y) / (2 * π * (Complex.cosh x + Real.cos (π * y))) := by
    unfold KK; push_cast; ring
  rw [Lth_eq, Lth_eq, hK, h3, e2]
  field_simp
  linear_combination h4

/-- **The telescoping sum.**  At zero displacement the logarithmic derivative in λ of the two sites is half the difference
of the endpoints of the edge angles θ + (n-2i)a, 0 ≤ i ≤ n. -/
theorem logDeriv_sites {n : ℕ} {θ x : ℝ} (hne : ∀ i ≤ n, Raw.phiH (x + ((θ + ((n:ℝ) - 2 * i) * (π*α) : ℝ) : ℂ) * Complex.I) ≠ 0) :
    DifferentiableAt ℂ (fun lam => sites α x lam n θ) 0 ∧
      logDeriv (fun lam => sites α x lam n θ) 0 = (Lth (θ + n * (π*α)) x - Lth (θ - n * (π*α)) x) / 2 := by
  have hφ : Differentiable ℂ Raw.phiH := by unfold Raw.phiH; fun_prop
  -- the factors of the two sites
  have d1 : ∀ w : ℂ, HasDerivAt (fun lam : ℂ => w + lam/2) (1/2) 0 := fun w => by
    simpa using ((hasDerivAt_id (0:ℂ)).div_const 2).const_add w
  have d2 : ∀ w : ℂ, HasDerivAt (fun lam : ℂ => w - lam/2) (-(1/2)) 0 := fun w => by
    simpa using ((hasDerivAt_id (0:ℂ)).div_const 2).const_sub w
  have f1 : ∀ w : ℂ, DifferentiableAt ℂ (fun lam : ℂ => Raw.phiH (w + lam/2)) 0 := fun w =>
    (hφ _).comp (0:ℂ) (d1 w).differentiableAt
  have f2 : ∀ w : ℂ, DifferentiableAt ℂ (fun lam : ℂ => Raw.phiH (w - lam/2)) 0 := fun w =>
    (hφ _).comp (0:ℂ) (d2 w).differentiableAt
  have g1 : ∀ w : ℂ, logDeriv (fun lam : ℂ => Raw.phiH (w + lam/2)) 0 = logDeriv Raw.phiH w / 2 := fun w => by
    have h := logDeriv_comp (f := Raw.phiH) (g := fun lam : ℂ => w + lam/2) (x := 0) (hφ _) (d1 w).differentiableAt
    rw [(d1 w).deriv, zero_div, add_zero] at h
    rw [← mul_one_div]; exact h
  have g2 : ∀ w : ℂ, logDeriv (fun lam : ℂ => Raw.phiH (w - lam/2)) 0 = -(logDeriv Raw.phiH w / 2) := fun w => by
    have h := logDeriv_comp (f := Raw.phiH) (g := fun lam : ℂ => w - lam/2) (x := 0) (hφ _) (d2 w).differentiableAt
    rw [(d2 w).deriv, zero_div, sub_zero] at h
    rw [← mul_one_div, ← mul_neg]; exact h
  set w : ℕ → ℂ := fun i => x + ((θ + ((n:ℝ) - 2 * i) * (π*α) : ℝ) : ℂ) * Complex.I with hw
  have e : (fun lam => sites α x lam n θ) = fun lam => ∏ i ∈ Finset.range n,
      (Raw.phiH (w i + lam/2) * Raw.phiH (w (i+1) - lam/2)) := funext fun lam => sites_edges α x lam n θ
  have hd : ∀ i ∈ Finset.range n, DifferentiableAt ℂ (fun lam => Raw.phiH (w i + lam/2) * Raw.phiH (w (i+1) - lam/2)) 0 :=
    fun i _ => (f1 _).mul (f2 _)
  rw [e]
  refine ⟨DifferentiableAt.fun_finsetProd hd, ?_⟩
  have hne' : ∀ i ∈ Finset.range n, Raw.phiH (w i + 0/2) * Raw.phiH (w (i+1) - 0/2) ≠ 0 := fun i hi => by
    rw [zero_div, add_zero, sub_zero]
    exact mul_ne_zero (hne i (Finset.mem_range.1 hi).le) (hne (i+1) (Finset.mem_range.1 hi))
  rw [logDeriv_fun_prod hne' hd]
  have h3 : ∀ i ∈ Finset.range n, logDeriv (fun lam => Raw.phiH (w i + lam/2) * Raw.phiH (w (i+1) - lam/2)) 0 =
      logDeriv Raw.phiH (w i) / 2 - logDeriv Raw.phiH (w (i+1)) / 2 := fun i hi => by
    have a1 : Raw.phiH (w i + 0/2) ≠ 0 := left_ne_zero_of_mul (hne' i hi)
    have a2 : Raw.phiH (w (i+1) - 0/2) ≠ 0 := right_ne_zero_of_mul (hne' i hi)
    rw [logDeriv_fun_mul (0:ℂ) a1 a2 (f1 _) (f2 _), g1, g2, ← sub_eq_add_neg]
  rw [Finset.sum_congr rfl h3, Finset.sum_range_sub' (fun i => logDeriv Raw.phiH (w i) / 2) n, ← sub_div]
  have e0 : w 0 = x + ((θ + n * (π*α) : ℝ) : ℂ) * Complex.I := by rw [hw]; push_cast; ring
  have en : w n = x + ((θ - n * (π*α) : ℝ) : ℂ) * Complex.I := by rw [hw]; push_cast; ring
  rw [e0, en]; rfl

/-- Separated edge angles give nonzero factors for real arguments. -/
theorem edge_phi_ne {n : ℕ} {θ δ : ℝ} (hδ : 0 < δ) (hs : ∀ i ≤ n, ∀ m : ℤ, δ ≤ |θ + ((n:ℝ) - 2 * i) * (π*α) - 2 * π * m|)
    (x : ℝ) {i : ℕ} (hi : i ≤ n) : Raw.phiH (x + ((θ + ((n:ℝ) - 2 * i) * (π*α) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
  intro h
  obtain ⟨m, -, h2⟩ := phiH_zero h
  have h3 := hs i hi m
  have e : θ + ((n:ℝ) - 2 * i) * (π*α) = 2 * π * m := by rw [← h2]; simp
  rw [e, sub_self, abs_zero] at h3
  linarith

/-- φ(x + iπs) ≠ 0 for real x and 0 < |s| < 2. -/
theorem phiH_real_ne {s : ℝ} (h0 : s ≠ 0) (h1 : |s| < 2) (x : ℝ) : Raw.phiH (x + (π * s : ℝ) * Complex.I) ≠ 0 := by
  intro h
  obtain ⟨m, -, h2⟩ := phiH_zero h
  have h3 : π * s = 2 * π * m := by rw [← h2]; simp
  have h4 : s = 2 * m := by
    have := Real.pi_pos
    have h5 : π * (s - 2 * m) = 0 := by linear_combination h3
    linarith [(mul_eq_zero.1 h5).resolve_left this.ne']
  have h5 : |(m:ℝ)| < 1 := by rw [h4, abs_mul, abs_two] at h1; linarith
  have h6 : m = 0 := by
    have : |m| < 1 := by exact_mod_cast h5
    exact Int.abs_lt_one_iff.1 this
  exact h0 (by rw [h4, h6]; simp)

/-- (L_{-πs} - L_{πs})/(2πi) = K_{1-s} for 0 < |s| < 2. -/
theorem Lth_sub {s : ℝ} (h0 : s ≠ 0) (h1 : |s| < 2) (x : ℝ) :
    Lth (-(π * s)) x - Lth (π * s) x = 2 * π * Complex.I * (KK (1 - s) x : ℝ) := by
  have h2 := phiH_real_ne h0 h1 x
  have h3 := phiH_real_ne (neg_ne_zero.2 h0) (by rwa [abs_neg]) x
  have e : π * (1 - (1 - s)) = π * s := by ring
  have e' : -(π * (1 - (1 - s))) = π * -s := by ring
  have h := Lth_KK (x := x) (y := 1 - s) (by rw [e]; exact h2) (by rw [e']; exact h3)
  rw [e] at h
  exact h

/-- K_{1-σy} = σ K_{1-y}, σ = ±1. -/
theorem KK_reflect {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (y x : ℝ) : KK (1 - σ * y) x = σ * KK (1 - y) x := by
  rcases hσ with rfl | rfl
  · rw [one_mul, one_mul]
  · have h := KK_period (-(1 - y)) x 1
    rw [KK_odd] at h
    rw [show 1 - -1 * y = -(1 - y) + 2 * ((1:ℤ):ℝ) by push_cast; ring, h]; ring

section legs
variable {J : ℕ} (h : Adm α J) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J)
include h h1 h2

/-- P_u at the phase π - φ_u + πt: the endpoints of the telescoping sum are L_{-π(σA-t)} and L_{π(σA+t)}. -/
theorem logDeriv_U {t : ℝ} (ht : |t| < (row α j).A) (x : ℝ) :
    DifferentiableAt ℂ (fun lam => sites α x lam (row α j).u (π - phU α j + π * t)) 0 ∧
      logDeriv (fun lam => sites α x lam (row α j).u (π - phU α j + π * t)) 0 =
        (Lth (-(π * ((row α j).σ * (row α j).A - t))) x - Lth (π * ((row α j).σ * (row α j).A + t)) x) / 2 := by
  obtain ⟨⟨m1, hm⟩, -, -⟩ := phases_int α j
  have hpos : 0 < π * ((row α j).A - |t|) := mul_pos Real.pi_pos (by linarith)
  obtain ⟨d1, d2⟩ := logDeriv_sites (α := α) (n := (row α j).u) (θ := π - phU α j + π * t) (x := x)
    fun i hi => edge_phi_ne hpos (fun i hi m => sep_U h h1 h2 t hi m) x hi
  refine ⟨d1, ?_⟩
  have hu : phU α j = π * (1 - (row α j).σ * (row α j).A) - (row α j).u * (π*α) := rfl
  rw [d2, Lth_mod x (1 - m1) (show π - phU α j + π * t + (row α j).u * (π*α) =
      -(π * ((row α j).σ * (row α j).A - t)) + 2 * π * ((1 - m1 : ℤ) : ℝ) by
        push_cast; linear_combination hu - 2 * hm),
    show π - phU α j + π * t - (row α j).u * (π*α) = π * ((row α j).σ * (row α j).A + t) by linear_combination -hu]

/-- P_v at the phase π - φ_v: the endpoints are L_{σπc} and L_{-σπc}. -/
theorem logDeriv_V (x : ℝ) :
    DifferentiableAt ℂ (fun lam => sites α x lam (row α j).v (π - phV α j)) 0 ∧
      logDeriv (fun lam => sites α x lam (row α j).v (π - phV α j)) 0 =
        -(Complex.I * π * ((row α j).σ * KK (1 - (row α j).c) x : ℝ)) := by
  obtain ⟨-, ⟨m2, hm⟩, -⟩ := phases_int α j
  have hI := h.inv j h2
  have hc := hI.c_pos
  have hpos : 0 < π * (row α j).c := mul_pos Real.pi_pos hc
  obtain ⟨d1, d2⟩ := logDeriv_sites (α := α) (n := (row α j).v) (θ := π - phV α j) (x := x)
    fun i hi => edge_phi_ne hpos (fun i hi m => sep_V h h1 h2 hi m) x hi
  refine ⟨d1, ?_⟩
  have hv : phV α j = π * (1 + (row α j).σ * (row α j).c) - (row α j).v * (π*α) := rfl
  have hσ : |(row α j).σ| = 1 := by rcases sg_cases α j with h3 | h3 <;> rw [h3] <;> simp
  have s0 : (row α j).σ * (row α j).c ≠ 0 := mul_ne_zero (fun h3 => by rw [h3, abs_zero] at hσ; exact zero_ne_one hσ) hc.ne'
  have s1 : |(row α j).σ * (row α j).c| < 2 := by
    rw [abs_mul, hσ, one_mul, abs_of_pos hc]; linarith [hI.c_le, hI.A_le]
  have h3 := Lth_sub s0 s1 x
  rw [KK_reflect (sg_cases α j)] at h3
  rw [d2, Lth_mod x (1 - m2) (show π - phV α j + (row α j).v * (π*α) =
      π * ((row α j).σ * (row α j).c) + 2 * π * ((1 - m2 : ℤ) : ℝ) by push_cast; linear_combination hv - 2 * hm),
    show π - phV α j - (row α j).v * (π*α) = -(π * ((row α j).σ * (row α j).c)) by linear_combination -hv]
  linear_combination (-1/2) * h3

/-- The two phases π - φ_u ± πt together: (iπ)⁻¹∂_λ gives σ (K_{1-A+t} + K_{1-A-t}). -/
theorem logDeriv_UU {t : ℝ} (ht : |t| < (row α j).A) (x : ℝ) :
    DifferentiableAt ℂ (fun lam => sites α x lam (row α j).u (π - phU α j + π * t) *
        sites α x lam (row α j).u (π - phU α j - π * t)) 0 ∧
      logDeriv (fun lam => sites α x lam (row α j).u (π - phU α j + π * t) * sites α x lam (row α j).u (π - phU α j - π * t)) 0 =
        Complex.I * π * ((row α j).σ * (KK (1 - (row α j).A + t) x + KK (1 - (row α j).A - t) x) : ℝ) := by
  have ht' : |(-t)| < (row α j).A := by rwa [abs_neg]
  obtain ⟨d1, d2⟩ := logDeriv_U h h1 h2 ht x
  obtain ⟨d3, d4⟩ := logDeriv_U h h1 h2 ht' x
  have hz : |((x:ℂ)).im| + |(0:ℂ).im| / 2 < π * ((row α j).A - |t|) := by
    simpa using mul_pos Real.pi_pos (show 0 < (row α j).A - |t| by linarith)
  have n1 : sites α x 0 (row α j).u (π - phU α j + π * t) ≠ 0 := sites_ne (fun i hi m => sep_U h h1 h2 t hi m) hz
  have n2 : sites α x 0 (row α j).u (π - phU α j + π * -t) ≠ 0 :=
    sites_ne (fun i hi m => sep_U h h1 h2 (-t) hi m) (by rwa [abs_neg])
  rw [show π - phU α j - π * t = π - phU α j + π * -t by ring]
  refine ⟨d1.mul d3, ?_⟩
  have e := logDeriv_fun_mul (f := fun lam => sites α x lam (row α j).u (π - phU α j + π * t))
    (g := fun lam => sites α x lam (row α j).u (π - phU α j + π * -t)) (0:ℂ) n1 n2 d1 d3
  rw [e, d2, d4]
  have hA1 := (h.inv j h2).A_le
  have hA0 : 0 < (row α j).A := lt_of_le_of_lt (abs_nonneg t) ht
  obtain ⟨t1, t2⟩ := abs_lt.1 ht
  have hs := sg_cases α j
  have k1 : ∀ s, |s| < (row α j).A →
      Lth (-(π * ((row α j).σ * (row α j).A - s))) x - Lth (π * ((row α j).σ * (row α j).A - s)) x =
        2 * π * Complex.I * (KK (1 - ((row α j).σ * (row α j).A - s)) x : ℝ) := fun s hs' => by
    obtain ⟨s1, s2⟩ := abs_lt.1 hs'
    refine Lth_sub ?_ ?_ x
    · rcases hs with h3 | h3 <;> rw [h3]
      · exact (by linarith : 0 < 1 * (row α j).A - s).ne'
      · exact (by linarith : -1 * (row α j).A - s < 0).ne
    · rcases hs with h3 | h3 <;> rw [h3, abs_lt] <;> constructor <;> linarith
  have k2 := k1 t ht
  have k3 := k1 (-t) ht'
  rw [sub_neg_eq_add] at k3 ⊢
  rw [← sub_eq_add_neg]
  have k4 : KK (1 - ((row α j).σ * (row α j).A - t)) x + KK (1 - ((row α j).σ * (row α j).A + t)) x =
      (row α j).σ * (KK (1 - (row α j).A + t) x + KK (1 - (row α j).A - t) x) := by
    rcases hs with h3 | h3
    · rw [h3, one_mul, one_mul, show 1 - ((row α j).A - t) = 1 - (row α j).A + t by ring,
        show 1 - ((row α j).A + t) = 1 - (row α j).A - t by ring]
    · have p1 := KK_reflect (Or.inr rfl : (-1:ℝ) = 1 ∨ (-1:ℝ) = -1) ((row α j).A + t) x
      have p2 := KK_reflect (Or.inr rfl : (-1:ℝ) = 1 ∨ (-1:ℝ) = -1) ((row α j).A - t) x
      rw [h3, show 1 - (-1 * (row α j).A - t) = 1 - -1 * ((row α j).A + t) by ring,
        show 1 - (-1 * (row α j).A + t) = 1 - -1 * ((row α j).A - t) by ring, p1, p2,
        show 1 - ((row α j).A + t) = 1 - (row α j).A - t by ring, show 1 - ((row α j).A - t) = 1 - (row α j).A + t by ring]
      ring
  have k5 : ((KK (1 - ((row α j).σ * (row α j).A - t)) x : ℝ) : ℂ) + (KK (1 - ((row α j).σ * (row α j).A + t)) x : ℝ) =
      ((row α j).σ * (KK (1 - (row α j).A + t) x + KK (1 - (row α j).A - t) x) : ℝ) := by rw [← k4]; push_cast; ring
  rw [← k5]
  linear_combination (1/2) * k2 + (1/2) * k3

/-- P_u at the phase π - φ_u: (iπ)⁻¹∂_λ gives (L_{-σπA} - L_{σπA})/(2πi) = σ K_{1-A}. -/
theorem logDeriv_U0 (hA0 : 0 < (row α j).A) (x : ℝ) :
    DifferentiableAt ℂ (fun lam => sites α x lam (row α j).u (π - phU α j)) 0 ∧
      logDeriv (fun lam => sites α x lam (row α j).u (π - phU α j)) 0 =
        Complex.I * π * ((row α j).σ * KK (1 - (row α j).A) x : ℝ) := by
  obtain ⟨d1, d2⟩ := logDeriv_U h h1 h2 (t := 0) (by rwa [abs_zero]) x
  rw [mul_zero, add_zero] at d1 d2
  refine ⟨d1, ?_⟩
  have hσ : |(row α j).σ| = 1 := by rcases sg_cases α j with h3 | h3 <;> rw [h3] <;> simp
  have s0 : (row α j).σ * (row α j).A ≠ 0 := mul_ne_zero (fun h3 => by rw [h3, abs_zero] at hσ; exact zero_ne_one hσ) hA0.ne'
  have s1 : |(row α j).σ * (row α j).A| < 2 := by
    rw [abs_mul, hσ, one_mul, abs_of_pos hA0]; linarith [(h.inv j h2).A_le]
  have h3 := Lth_sub s0 s1 x
  rw [KK_reflect (sg_cases α j)] at h3
  rw [d2, sub_zero, add_zero]
  linear_combination (1/2) * h3

end legs

/-- The remaining factors have no zero for |Im z| + |Im λ|/2 < π(A_j - d_k) if j ≤ k, and < π(A_k - d_j) if j > k.  This is
the separation in the proof: the bound is positive by `sep_pos`. -/
theorem rest_ne (hL : IsLen α N) {k j : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ N) (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) {z lam : ℂ}
    (hz : |z.im| + |lam.im| / 2 < π * if j ≤ k then (row α j).A - (row α k).d else (row α k).A - (row α j).d) :
    restR α k j z lam ≠ 0 ∧ restB α N k j z lam ≠ 0 := by
  have hπ := Real.pi_pos
  -- one factor P_u at the phase π - φ_u + πt
  have hU : ∀ {i J : ℕ}, 1 ≤ i → i ≤ J → (J:ℕ∞) ≤ N → ∀ t : ℝ, |z.im| + |lam.im| / 2 < π * ((row α i).A - |t|) →
      sites α z lam (row α i).u (π - phU α i + π * t) ≠ 0 := fun h3 h4 h5 t h6 =>
    sites_ne (fun n hn m => sep_U (hL.adm (h3.trans h4) h5) h3 h4 t hn m) h6
  have hR : restR α k j z lam ≠ 0 := by
    unfold restR
    by_cases hjk : j ≤ k
    · rw [ite_eq_left hjk] at hz ⊢
      have hd := (sep_pos hL h1 hjk hk2).1
      refine mul_ne_zero (hU h1 hjk hk2 _ (by rwa [abs_of_nonneg hd])) ?_
      rw [show π - phU α j - π * (row α k).d = π - phU α j + π * -(row α k).d by ring]
      exact hU h1 hjk hk2 _ (by rwa [abs_neg, abs_of_nonneg hd])
    · rw [ite_eq_right hjk] at hz ⊢
      have hkj : k ≤ j := (not_le.1 hjk).le
      have hd := (sep_pos hL hk hkj h2).1
      by_cases hS : SameRun α k j
      · rw [ite_eq_left hS]
        refine mul_ne_zero (hU hk hkj h2 _ (by rwa [abs_of_nonneg hd])) ?_
        rw [show π - phU α k - π * (row α j).d = π - phU α k + π * -(row α j).d by ring]
        exact hU hk hkj h2 _ (by rwa [abs_neg, abs_of_nonneg hd])
      · rw [ite_eq_right hS]; exact one_ne_zero
  refine ⟨hR, ?_⟩
  unfold restB
  by_cases hN : (j:ℕ∞) < N
  · rw [ite_eq_left hN]; exact hR
  · rw [ite_eq_right hN]
    by_cases hO : j ≤ k ∨ SameRun α k j
    · rw [ite_eq_left hO]
      have hkj : k ≤ j := by
        have : (k:ℕ∞) ≤ j := hk2.trans (not_lt.1 hN)
        exact_mod_cast this
      have h3 := hU hk hkj h2 0 ?_
      · rwa [mul_zero, add_zero] at h3
      · refine hz.trans_le (mul_le_mul_of_nonneg_left ?_ hπ.le)
        rw [abs_zero, sub_zero]
        by_cases hjk : j ≤ k
        · obtain rfl : j = k := le_antisymm hjk hkj
          rw [ite_eq_left hjk]; linarith [(sep_pos hL h1 le_rfl hk2).1]
        · rw [ite_eq_right hjk]; linarith [(sep_pos hL hk hkj h2).1]
    · rw [ite_eq_right hO]; exact one_ne_zero

/-- The remaining factors in the numerator of e^{l_j} have no zero for |Im z| + |Im λ|/2 < πc_k at j = k, and < πA_k in the
first row of the next run. -/
theorem restN_ne (hL : IsLen α N) {k j : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ N) {z lam : ℂ}
    (hz : |z.im| + |lam.im| / 2 < π * if j = k then (row α k).c else (row α k).A) : restN α k j z lam ≠ 0 := by
  have hA := hL.adm hk hk2
  unfold restN
  by_cases hjk : j = k
  · rw [ite_eq_left hjk] at hz ⊢
    exact sites_ne (fun n hn m => sep_V hA hk le_rfl hn m) hz
  · rw [ite_eq_right hjk] at hz ⊢
    by_cases hX : NextRun α k j
    · rw [ite_eq_left hX]
      have h3 : sites α z lam (row α k).u (π - phU α k + π * 0) ≠ 0 :=
        sites_ne (fun n hn m => sep_U hA hk le_rfl 0 hn m) (by rwa [abs_zero, sub_zero])
      rwa [mul_zero, add_zero] at h3
    · rw [ite_eq_right hX]; exact one_ne_zero

/-! ### The first formula of (4.30) -/

/-- R_j, the contribution of the removed factors to δh_j = h_j - h_j|_{λ=0} as a function of z = x₀ - x and λ, after equal
factors are cancelled. -/
def Rj (α : ℝ) (k j : ℕ) (z lam : ℂ) : ℂ := Complex.log ((restR α k j z lam)⁻¹ / (restR α k j z 0)⁻¹)

/-- B_j, the contribution of the removed factors to δl_j. -/
def Bj (α : ℝ) (N : ℕ∞) (k j : ℕ) (z lam : ℂ) : ℂ :=
  Complex.log (restN α k j z lam / restB α N k j z lam / (restN α k j z 0 / restB α N k j z 0))

theorem rest_ne_re {k j : ℕ} {z lam : ℂ} (hz : |lam.re| / 2 < |z.re|) :
    restR α k j z lam ≠ 0 ∧ restB α N k j z lam ≠ 0 ∧ restN α k j z lam ≠ 0 := by
  have h : ∀ n θ, sites α z lam n θ ≠ 0 := fun n θ => sites_ne_re hz
  have hR : restR α k j z lam ≠ 0 := by
    unfold restR; split_ifs
    exacts [mul_ne_zero (h _ _) (h _ _), mul_ne_zero (h _ _) (h _ _), one_ne_zero]
  refine ⟨hR, ?_, ?_⟩
  · unfold restB; split_ifs; exacts [hR, h _ _, one_ne_zero]
  · unfold restN; split_ifs; exacts [h _ _, h _ _, one_ne_zero]

theorem num_ne_re {k j : ℕ} {x₀ x lam : ℂ} (hz : |lam.re| / 2 < |(x₀ - x).re|) :
    numR α k j x₀ x lam ≠ 0 ∧ denB α N k j x₀ x lam ≠ 0 := by
  have h : ∀ n θ, sites α (x₀ - x) lam n θ ≠ 0 := fun n θ => sites_ne_re hz
  refine ⟨by rw [numR_eq]; exact mul_ne_zero (h _ _) (h _ _), ?_⟩
  unfold denB
  split_ifs
  · rw [denR_eq]; exact mul_ne_zero (h _ _) (h _ _)
  · rw [cutF_eq]; exact h _ _

/-- For x ≠ x₀ and small λ the function R_j is the logarithm of the quotient of the factors removed from the numerator and
from the denominator of e^{h_j}, divided by its value at λ = 0. -/
theorem Rj_eq_quot (hL : IsLen α N) {k j : ℕ} (hk : 1 ≤ k) (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) {x₀ x lam : ℂ}
    (hz : |lam.re| / 2 < |(x₀ - x).re|) : Rj α k j (x₀ - x) lam =
      Complex.log (numR α k j x₀ x lam / denR α k j x₀ x lam / (numR α k j x₀ x 0 / denR α k j x₀ x 0)) := by
  have h0 : |(0:ℂ).re| / 2 < |(x₀ - x).re| := by
    rw [Complex.zero_re, abs_zero, zero_div]; exact lt_of_le_of_lt (by positivity) hz
  have e : ∀ {l : ℂ}, |l.re| / 2 < |(x₀ - x).re| → numR α k j x₀ x l / denR α k j x₀ x l = (restR α k j (x₀ - x) l)⁻¹ :=
    fun {l} hl => by
      rw [← cancel_R hL hk h1 h2, div_mul_eq_div_div, div_self (num_ne_re (N := N) hl).1, one_div]
  unfold Rj; rw [e hz, e h0]

/-- For x ≠ x₀ and small λ the function B_j is the logarithm of the corresponding quotient for e^{l_j}. -/
theorem Bj_eq_quot (hL : IsLen α N) {k j : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ N) (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) {x₀ x lam : ℂ}
    (hz : |lam.re| / 2 < |(x₀ - x).re|) : Bj α N k j (x₀ - x) lam =
      Complex.log (numB α N k j x₀ x lam / denB α N k j x₀ x lam / (numB α N k j x₀ x 0 / denB α N k j x₀ x 0)) := by
  have h0 : |(0:ℂ).re| / 2 < |(x₀ - x).re| := by
    rw [Complex.zero_re, abs_zero, zero_div]; exact lt_of_le_of_lt (by positivity) hz
  have e : ∀ {l : ℂ}, |l.re| / 2 < |(x₀ - x).re| → numB α N k j x₀ x l / denB α N k j x₀ x l =
      restN α k j (x₀ - x) l / restB α N k j (x₀ - x) l := fun {l} hl => by
    rw [div_eq_div_iff (num_ne_re hl).2 (rest_ne_re hl).2.1, cancel_B hL hk hk2 h1 h2, mul_comm]
  unfold Bj; rw [e hz, e h0]

/-- r'_j of (4.30) as a function of x₀ - x: -2C_{d_k}M'_j for j ≤ k, -2C_{d_j}M'_k for j > k in the same run, and zero
otherwise.  Here KK2 (1-A) d = K_{1-A+d} + K_{1-A-d} has the transform 2C_d S_{1-A}. -/
def rker (α : ℝ) (k j : ℕ) (x : ℝ) : ℝ :=
  if j ≤ k then -((row α j).σ * KK2 (1 - (row α j).A) (row α k).d x)
  else if SameRun α k j then -((row α k).σ * KK2 (1 - (row α k).A) (row α j).d x) else 0

/-- The derivative of B_j as a function of x₀ - x: r'_j/m_j, plus N'_k at k and M'_k at the first row of the next run. -/
def bker (α : ℝ) (k j : ℕ) (x : ℝ) : ℝ :=
  rker α k j x / mr α j + ((if j = k then -((row α k).σ * KK (1 - (row α k).c) x) else 0) +
    if NextRun α k j then (row α k).σ * KK (1 - (row α k).A) x else 0)

/-- q is differentiable and nonzero at 0 with the logarithmic derivative c. -/
def LogD (q : ℂ → ℂ) (c : ℂ) : Prop := DifferentiableAt ℂ q 0 ∧ q 0 ≠ 0 ∧ logDeriv q 0 = c

theorem LogD.one : LogD (fun _ => 1) 0 :=
  ⟨differentiableAt_const _, one_ne_zero, by rw [logDeriv_const]; rfl⟩

theorem LogD.div {p q : ℂ → ℂ} {a b : ℂ} (hp : LogD p a) (hq : LogD q b) : LogD (fun lam => p lam / q lam) (a - b) :=
  ⟨hp.1.div hq.1 hq.2.1, div_ne_zero hp.2.1 hq.2.1, by
    rw [logDeriv_fun_div (0:ℂ) hp.2.1 hq.2.1 hp.1 hq.1, hp.2.2, hq.2.2]⟩

theorem LogD.hasDerivAt {q : ℂ → ℂ} {c : ℂ} (h : LogD q c) : HasDerivAt (fun lam => Complex.log (q lam / q 0)) c 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  have e := (h1.hasDerivAt.div_const (q 0)).clog (by rw [div_self h2]; exact Complex.one_mem_slitPlane)
  rw [div_self h2, div_one, ← logDeriv_apply, h3] at e
  exact e

theorem restR_logD (hL : IsLen α N) {k j : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ N) (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (x : ℝ) :
    LogD (fun lam => restR α k j x lam) (-(Complex.I * π * (rker α k j x : ℝ))) := by
  have hz : |((x:ℂ)).im| + |(0:ℂ).im| / 2 < π * if j ≤ k then (row α j).A - (row α k).d else (row α k).A - (row α j).d := by
    have h3 : 0 < if j ≤ k then (row α j).A - (row α k).d else (row α k).A - (row α j).d := by
      split_ifs with h
      · linarith [(sep_pos hL h1 h hk2).2.1]
      · linarith [(sep_pos hL hk (not_le.1 h).le h2).2.1]
    simpa using mul_pos Real.pi_pos h3
  have hne := (rest_ne hL hk hk2 h1 h2 hz).1
  unfold LogD
  unfold rker KK2
  unfold restR at hne ⊢
  by_cases hjk : j ≤ k
  · simp only [ite_eq_left hjk] at hne ⊢
    obtain ⟨p1, p2, -⟩ := sep_pos hL h1 hjk hk2
    obtain ⟨d1, d2⟩ := logDeriv_UU (hL.adm hk hk2) h1 hjk (t := (row α k).d) (by rwa [abs_of_nonneg p1]) x
    refine ⟨d1, hne, d2.trans ?_⟩
    push_cast; ring
  · simp only [ite_eq_right hjk] at hne ⊢
    have hkj : k ≤ j := (not_le.1 hjk).le
    by_cases hS : SameRun α k j
    · simp only [ite_eq_left hS] at hne ⊢
      obtain ⟨p1, p2, -⟩ := sep_pos hL hk hkj h2
      obtain ⟨d1, d2⟩ := logDeriv_UU (hL.adm h1 h2) hk hkj (t := (row α j).d) (by rwa [abs_of_nonneg p1]) x
      refine ⟨d1, hne, d2.trans ?_⟩
      push_cast; ring
    · simp only [ite_eq_right hS]
      have h3 := LogD.one
      rw [Complex.ofReal_zero, mul_zero, neg_zero]
      exact h3

theorem restB_logD (hL : IsLen α N) {k j : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ N) (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (x : ℝ) :
    LogD (fun lam => restB α N k j x lam) (-(Complex.I * π * (rker α k j x / mr α j : ℝ))) := by
  by_cases hN : (j:ℕ∞) < N
  · have h := restR_logD hL hk hk2 h1 h2 x
    unfold restB
    simp only [ite_eq_left hN]
    rwa [mr_one hL h1 hN, div_one]
  · have hNj : N = j := le_antisymm (not_lt.1 hN) h2
    have hd : (row α j).d = 0 := (hL.last j hNj).2
    have hm : mr α j = 2 := ite_eq_left hd
    have hkj : k ≤ j := by rw [hNj] at hk2; exact_mod_cast hk2
    have hA := hL.adm hk hk2
    have hpos : 0 < (row α k).A := (hA.inv k le_rfl).c_pos.trans_le (hA.inv k le_rfl).c_le
    unfold restB rker KK2
    simp only [ite_eq_right hN]
    by_cases hO : j ≤ k ∨ SameRun α k j
    · simp only [ite_eq_left hO]
      obtain ⟨d1, d2⟩ := logDeriv_U0 hA hk le_rfl hpos x
      have hne : sites α x 0 (row α k).u (π - phU α k + π * 0) ≠ 0 :=
        sites_ne (fun n hn m => sep_U hA hk le_rfl 0 hn m) (by simpa using mul_pos Real.pi_pos hpos)
      rw [mul_zero, add_zero] at hne
      refine ⟨d1, hne, d2.trans ?_⟩
      have e : (if j ≤ k then -((row α j).σ * (KK (1 - (row α j).A + (row α k).d) x + KK (1 - (row α j).A - (row α k).d) x))
          else if SameRun α k j then
            -((row α k).σ * (KK (1 - (row α k).A + (row α j).d) x + KK (1 - (row α k).A - (row α j).d) x)) else 0) =
          -(2 * ((row α k).σ * KK (1 - (row α k).A) x)) := by
        by_cases hjk : j ≤ k
        · obtain rfl : j = k := le_antisymm hjk hkj
          rw [ite_eq_left hjk, hd, add_zero, sub_zero]; ring
        · rw [ite_eq_right hjk, ite_eq_left (hO.resolve_left hjk), hd, add_zero, sub_zero]; ring
      rw [e, hm]; push_cast; ring
    · simp only [ite_eq_right hO]
      rw [ite_eq_right (fun h => hO (Or.inl h)), ite_eq_right (fun h => hO (Or.inr h)), zero_div, Complex.ofReal_zero, mul_zero,
        neg_zero]
      exact LogD.one

theorem restN_logD (hL : IsLen α N) {k : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ N) (j : ℕ) (x : ℝ) :
    LogD (fun lam => restN α k j x lam) (Complex.I * π * ((if j = k then -((row α k).σ * KK (1 - (row α k).c) x) else 0) +
      if NextRun α k j then (row α k).σ * KK (1 - (row α k).A) x else 0 : ℝ)) := by
  have hA := hL.adm hk hk2
  have hI := hA.inv k le_rfl
  have hpos : 0 < (row α k).A := hI.c_pos.trans_le hI.c_le
  have hz : |((x:ℂ)).im| + |(0:ℂ).im| / 2 < π * if j = k then (row α k).c else (row α k).A := by
    have h3 : 0 < if j = k then (row α k).c else (row α k).A := by split_ifs; exacts [hI.c_pos, hpos]
    simpa using mul_pos Real.pi_pos h3
  have hne := restN_ne hL hk hk2 hz
  unfold LogD
  unfold restN at hne ⊢
  by_cases hjk : j = k
  · have hX : ¬ NextRun α k j := fun h => absurd h.1 (by omega)
    simp only [ite_eq_left hjk, ite_eq_right hX] at hne ⊢
    obtain ⟨d1, d2⟩ := logDeriv_V hA hk le_rfl x
    refine ⟨d1, hne, d2.trans ?_⟩
    push_cast; ring
  · simp only [ite_eq_right hjk] at hne ⊢
    by_cases hX : NextRun α k j
    · simp only [ite_eq_left hX] at hne ⊢
      obtain ⟨d1, d2⟩ := logDeriv_U0 hA hk le_rfl hpos x
      refine ⟨d1, hne, d2.trans ?_⟩
      push_cast; ring
    · simp only [ite_eq_right hX]
      rw [add_zero, Complex.ofReal_zero, mul_zero]
      exact LogD.one

/-- **(4.30), first formula.**  For one pair of dimension D_k the derivative (iπ)⁻¹∂_λ R_j at λ = 0 is r'_j(x₀ - x), for all
rows j, k of a finite or infinite table and every real x₀ - x. -/
theorem hasDerivAt_Rj (hL : IsLen α N) {k j : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ N) (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (x : ℝ) :
    HasDerivAt (fun lam => Rj α k j x lam) (Complex.I * π * (rker α k j x : ℝ)) 0 := by
  have h := (LogD.one.div (restR_logD hL hk hk2 h1 h2 x)).hasDerivAt
  rw [zero_sub, neg_neg] at h
  simp only [one_div] at h
  exact h

/-- (iπ)⁻¹∂_λ B_j at λ = 0 is r'_j/m_j, plus N'_k at j = k and M'_k at the first row of the next run (08_easyplane.tex,
after (4.30)). -/
theorem hasDerivAt_Bj (hL : IsLen α N) {k j : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ N) (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (x : ℝ) :
    HasDerivAt (fun lam => Bj α N k j x lam) (Complex.I * π * (bker α k j x : ℝ)) 0 := by
  have h := ((restN_logD hL hk hk2 j x).div (restB_logD hL hk hk2 h1 h2 x)).hasDerivAt
  refine h.congr_deriv ?_
  unfold bker; push_cast; ring

/-- The same derivative of the logarithm of the quotient without cancellation, for x ≠ x₀. -/
theorem hasDerivAt_quotR (hL : IsLen α N) {k j : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ N) (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) {x₀ x : ℝ}
    (hx : x ≠ x₀) : HasDerivAt (fun lam => Complex.log (numR α k j x₀ x lam / denR α k j x₀ x lam /
      (numR α k j x₀ x 0 / denR α k j x₀ x 0))) (Complex.I * π * (rker α k j (x₀ - x) : ℝ)) 0 := by
  have h := hasDerivAt_Rj hL hk hk2 h1 h2 (x₀ - x)
  have h3 : ∀ᶠ lam : ℂ in 𝓝 0, |lam.re| / 2 < |((x₀:ℂ) - x).re| := by
    refine ContinuousAt.eventually_lt (f := fun lam : ℂ => |lam.re| / 2) (by fun_prop) continuousAt_const ?_
    simpa using sub_ne_zero.2 hx.symm
  refine h.congr_of_eventuallyEq (h3.mono fun lam hl => ?_)
  change _ = Rj α k j ((x₀ - x : ℝ) : ℂ) lam
  rw [Complex.ofReal_sub, Rj_eq_quot hL hk h1 h2 hl]

/-- The same for B_j. -/
theorem hasDerivAt_quotB (hL : IsLen α N) {k j : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ N) (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) {x₀ x : ℝ}
    (hx : x ≠ x₀) : HasDerivAt (fun lam => Complex.log (numB α N k j x₀ x lam / denB α N k j x₀ x lam /
      (numB α N k j x₀ x 0 / denB α N k j x₀ x 0))) (Complex.I * π * (bker α k j (x₀ - x) : ℝ)) 0 := by
  have h := hasDerivAt_Bj hL hk hk2 h1 h2 (x₀ - x)
  have h3 : ∀ᶠ lam : ℂ in 𝓝 0, |lam.re| / 2 < |((x₀:ℂ) - x).re| := by
    refine ContinuousAt.eventually_lt (f := fun lam : ℂ => |lam.re| / 2) (by fun_prop) continuousAt_const ?_
    simpa using sub_ne_zero.2 hx.symm
  refine h.congr_of_eventuallyEq (h3.mono fun lam hl => ?_)
  change _ = Bj α N k j ((x₀ - x : ℝ) : ℂ) lam
  rw [Complex.ofReal_sub, Bj_eq_quot hL hk hk2 h1 h2 hl]

/-! ### Transforms -/

/-- The widths of the kernels: |1 - A_j ± d_k| < 1 for j ≤ k, |1 - A_j| < 1 and |1 - c_j| < 1. -/
theorem width_bounds (hL : IsLen α N) {k j : ℕ} (h1 : 1 ≤ j) (hjk : j ≤ k) (hk2 : (k:ℕ∞) ≤ N) :
    |1 - (row α j).A + (row α k).d| < 1 ∧ |1 - (row α j).A - (row α k).d| < 1 := by
  obtain ⟨p1, p2, p3, -⟩ := sep_pos hL h1 hjk hk2
  constructor <;> rw [abs_lt] <;> constructor <;> linarith

theorem width_one (hL : IsLen α N) {k : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ N) :
    |1 - (row α k).A| < 1 ∧ |1 - (row α k).c| < 1 := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := sep_pos hL hk le_rfl hk2
  constructor <;> rw [abs_lt] <;> constructor <;> linarith

/-- The transform of -σ KK2 (1-A) d is -2C_d σ S_{1-A}. -/
theorem ft_KK_pair {A d : ℝ} (h1 : |1 - A + d| < 1) (h2 : |1 - A - d| < 1) (σ κ : ℝ) :
    CI (fun x => -(σ * KK2 (1 - A) d x)) ∧
      ft (fun x => -(σ * KK2 (1 - A) d x)) κ = ((-2 * Ch d κ * (σ * Sh (1 - A) κ) : ℝ) : ℂ) := by
  have e : (fun x => -(σ * KK2 (1 - A) d x)) = fun x => (-σ) * KK2 (1 - A) d x := funext fun x => by ring
  have c : CI (KK2 (1 - A) d) := (ci_KK h1.le).add (ci_KK h2.le)
  rw [e]
  refine ⟨c.smul _, ?_⟩
  rw [ft_smul, ft_KK2 h1 h2]
  push_cast; ring

/-- r'_j is continuous, bounded and integrable, with the transform in (4.30). -/
theorem ft_rker (hL : IsLen α N) {k j : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ N) (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (κ : ℝ) :
    CI (rker α k j) ∧ ft (rker α k j) κ = (rs α κ k j : ℂ) := by
  by_cases hjk : j ≤ k
  · obtain ⟨b1, b2⟩ := width_bounds hL h1 hjk hk2
    have e : rker α k j = fun x => -((row α j).σ * KK2 (1 - (row α j).A) (row α k).d x) := funext fun x => ite_eq_left hjk
    rw [e, rs_le hjk]
    exact ft_KK_pair b1 b2 _ κ
  · have hkj : k ≤ j := (not_le.1 hjk).le
    by_cases hS : SameRun α k j
    · obtain ⟨b1, b2⟩ := width_bounds hL hk hkj h2
      have e : rker α k j = fun x => -((row α k).σ * KK2 (1 - (row α k).A) (row α j).d x) :=
        funext fun x => by unfold rker; rw [ite_eq_right hjk, ite_eq_left hS]
      rw [e, rs_same hS]
      exact ft_KK_pair b1 b2 _ κ
    · have e : rker α k j = fun _ => 0 := funext fun x => by unfold rker; rw [ite_eq_right hjk, ite_eq_right hS]
      rw [e, rs_other (not_le.1 hjk) hS, ft_zero]
      exact ⟨CI.zero, by simp⟩

/-- B'_j is continuous, bounded and integrable, with the transform r'_j/m_j + 1_{j=k} N'_k + 1_{next run} M'_k. -/
theorem ft_bker (hL : IsLen α N) {k j : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ N) (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (κ : ℝ) :
    CI (bker α k j) ∧ ft (bker α k j) κ = (bs α κ k j : ℂ) := by
  obtain ⟨c1, e1⟩ := ft_rker hL hk hk2 h1 h2 κ
  obtain ⟨w1, w2⟩ := width_one hL hk hk2
  have c2 : CI (fun x => if j = k then (-(row α k).σ) * KK (1 - (row α k).c) x else 0) := CI.ite fun _ => (ci_KK w2.le).smul _
  have c3 : CI (fun x => if NextRun α k j then (row α k).σ * KK (1 - (row α k).A) x else 0) :=
    CI.ite fun _ => (ci_KK w1.le).smul _
  have c4 : CI (fun x => (mr α j)⁻¹ * rker α k j x) := c1.smul _
  have e : bker α k j = fun x => (mr α j)⁻¹ * rker α k j x + ((if j = k then (-(row α k).σ) * KK (1 - (row α k).c) x else 0) +
      if NextRun α k j then (row α k).σ * KK (1 - (row α k).A) x else 0) := funext fun x => by
    unfold bker; rw [neg_mul, div_eq_inv_mul]
  rw [e]
  refine ⟨c4.add (c2.add c3), ?_⟩
  rw [ft_add c4.int (c2.add c3).int, ft_add c2.int c3.int, ft_smul, ft_ite, ft_ite, ft_smul, ft_smul, ft_KK w1, ft_KK w2, e1]
  unfold bs Ns Ms
  push_cast
  split_ifs <;> push_cast <;> ring

/-- **(4.30).**  a^{(k)} = B' - 𝒦r' as functions of x₀ - x, for all rows of a finite or infinite table, where r' and B' are
the derivatives of the logarithms of the removed factors and a^{(k)} has the transforms -σ_k/C_{c_k} at j = k,
-σ_j C_{d_k}/(C_{c_j}C_{d_j}) at the interchanges j < k, and zero otherwise. -/
theorem source_kernel (hL : IsLen α N) {k j : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ N) (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (x : ℝ) :
    aker α k j x = bker α k j x - KP α N (rker α k) j x := by
  have hA := hL.adm hk hk2
  have cr : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → CI (rker α k i) := fun i a b => (ft_rker hL hk hk2 a b 0).1
  have cK := ci_KP hL cr h1 h2
  have cb := (ft_bker hL hk hk2 h1 h2 0).1
  have cs : CI (fun x => bker α k j x + (-1) * KP α N (rker α k) j x) := cb.add (cK.smul _)
  have h := ft_inj (aker_ci hA le_rfl j) cs fun κ => by
    rw [ft_aker hA le_rfl j κ, ft_add cb.int (cK.smul (-1)).int, ft_smul,
      ft_KP hL cr (φ := rs α κ k) (fun i a b => (ft_rker hL hk hk2 a b κ).2) h1 h2, (ft_bker hL hk hk2 h1 h2 κ).2,
      ← planesource hL κ hk hk2 h1 h2]
    push_cast; ring
  rw [congrFun h x]; ring

/-! ### The thermal pair -/

/-- The first row belongs to the thermal pair: D_1 = 2 and φ_{D_1} = 0. -/
theorem thermal_row (α : ℝ) : dimD α 1 = 2 ∧ phD α 1 = 0 := by
  refine ⟨rfl, ?_⟩
  unfold phD; rw [(phases_one α).1, (phases_one α).2]; ring

/-- For the thermal pair, k = 1 and λ = 2i sin(a)β, the derivatives of R_j and B_j in β at 0 are -2π sin(a) r'_j and
-2π sin(a) B'_j. -/
theorem thermal_deriv (hL : IsLen α N) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (x : ℝ) :
    HasDerivAt (fun β : ℂ => Rj α 1 j x (2 * Complex.I * (Real.sin (π*α) : ℝ) * β))
        ((-(2 * π * Real.sin (π*α)) * rker α 1 j x : ℝ) : ℂ) 0 ∧
      HasDerivAt (fun β : ℂ => Bj α N 1 j x (2 * Complex.I * (Real.sin (π*α) : ℝ) * β))
        ((-(2 * π * Real.sin (π*α)) * bker α 1 j x : ℝ) : ℂ) 0 := by
  have hN : ((1:ℕ):ℕ∞) ≤ N := le_trans (by exact_mod_cast h1) h2
  have h3 : HasDerivAt (fun β : ℂ => 2 * Complex.I * (Real.sin (π*α) : ℝ) * β) (2 * Complex.I * (Real.sin (π*α) : ℝ)) 0 := by
    simpa using (hasDerivAt_id (0:ℂ)).const_mul (2 * Complex.I * ((Real.sin (π*α) : ℝ) : ℂ))
  refine ⟨((hasDerivAt_Rj hL le_rfl hN h1 h2 x).comp_of_eq 0 h3 (mul_zero _).symm).congr_deriv ?_,
    ((hasDerivAt_Bj hL le_rfl hN h1 h2 x).comp_of_eq 0 h3 (mul_zero _).symm).congr_deriv ?_⟩
  · push_cast; linear_combination (2 * π * Complex.sin (π*α) * rker α 1 j x) * Complex.I_sq
  · push_cast; linear_combination (2 * π * Complex.sin (π*α) * bker α 1 j x) * Complex.I_sq

/-- For the thermal pair B - 𝒦R has the linear coefficient 4π sin(a) e₁ s_α, and (s_α * R_1)(0) has the linear coefficient
e_* - Δ (08_easyplane.tex, after (4.30)). -/
theorem thermal_elim (hL : IsLen α N) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (x : ℝ) :
    -(2 * π * Real.sin (π*α)) * (bker α 1 j x - KP α N (rker α 1) j x) = (if j = 1 then 4 * π * Real.sin (π*α) * sP α x else 0) ∧
      conv (sP α) (fun y => -(2 * π * Real.sin (π*α)) * rker α 1 1 y) 0 = eStar α - Real.cos (π*α) := by
  have hN : ((1:ℕ):ℕ∞) ≤ N := le_trans (by exact_mod_cast h1) h2
  constructor
  · rw [← source_kernel hL le_rfl hN h1 h2]
    unfold aker
    by_cases hj : j = 1
    · rw [ite_eq_left hj, ite_eq_left hj]
      change _ * (-(1:ℝ) * 2 * sP α x) = _
      ring
    · rw [ite_eq_right hj, ite_eq_right hj, ite_eq_right (fun h => absurd h.1 (by omega)), mul_zero]
  · have e : ∀ y, rker α 1 1 y = -KK2 α (1 - 2*α) y := fun y => by
      unfold rker
      rw [ite_eq_left le_rfl]
      change -((1:ℝ) * KK2 (1 - (1 - α)) (1 - α - α) y) = _
      rw [one_mul, sub_sub_cancel, show 1 - α - α = 1 - 2*α by ring]
    rw [← (thermal_first hL.pos hL.le_half).2]
    unfold conv
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [e]; ring

#print axioms row_after
#print axioms phase_shift
#print axioms next_phase
#print axioms cancel_R
#print axioms cancel_B
#print axioms mult_R_row
#print axioms mult_B_row
#print axioms mult_B_end
#print axioms sep_U
#print axioms sep_V
#print axioms rest_ne
#print axioms restN_ne
#print axioms logDeriv_sites
#print axioms Rj_eq_quot
#print axioms Bj_eq_quot
#print axioms hasDerivAt_Rj
#print axioms hasDerivAt_Bj
#print axioms hasDerivAt_quotR
#print axioms hasDerivAt_quotB
#print axioms ft_rker
#print axioms ft_bker
#print axioms source_kernel
#print axioms thermal_deriv
#print axioms thermal_elim
end XXZ.AnnalsGibbs.TBA.Plane.Src
end
