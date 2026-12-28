import AnnalsGibbs.ClaudeTBAMainF2

/-!
Statement file for (4.30), eq:planesource (08_easyplane.tex, l. 245-306): the source of the elimination for one pair of strings
of dimension D_k = u_k + v_k, as an identity of Fourier multipliers at a real point κ.  The rows are the stages of Definition
1.1, `pair α j` = (u_j, A_j, σ_j, v_j, B_j), c_j = B_j, d_j = A_j - B_j, C_x(κ) = cosh(πxκ) = `chP x κ` and S_x(κ) = `shP x κ`.
That r' and B' are the derivatives of the factors removed from the finite chain is not asserted here. -/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Classical

namespace XXZ.AnnalsGibbs.TBA.Main
open Plane

/-- The triples are interchanged after row j: 0 < d_j < c_j, that is δ_j = 1. -/
def SwitchP (α : ℝ) (j : ℕ) : Prop := 0 < (pair α j).A - (pair α j).B ∧ (pair α j).A - (pair α j).B < (pair α j).B

/-- (4.21) for Fourier multipliers at the real point κ:
(𝒦φ)_j = ε_jφ_{j-1}/(2C_{c_j}) + φ_{j+1}/(2C_{c_{j+1}}) + δ_jC_{c_j-d_j}φ_j/(2C_{c_j}C_{d_j}). -/
def KmulP (α κ : ℝ) (φ : ℕ → ℝ) (j : ℕ) : ℝ :=
  (if 2 ≤ j then (pair α j).σ * (pair α (j-1)).σ * (1 / (2 * chP (pair α j).B κ) * φ (j-1)) else 0) +
  (if (pair α j).B < (pair α j).A then 1 / (2 * chP (pair α (j+1)).B κ) * φ (j+1) else 0) +
  (if SwitchP α j then chP ((pair α j).B - ((pair α j).A - (pair α j).B)) κ /
    (2 * chP (pair α j).B κ * chP ((pair α j).A - (pair α j).B) κ) * φ j else 0)

/-- r'_j of (4.30) for one pair of dimension D_k, with M'_j = σ_jS_{1-A_j}: -2C_{d_k}M'_j for j ≤ k, -2C_{d_j}M'_k for j > k in
the same run (no interchange after the rows k, …, j-1), and 0 otherwise. -/
def rSrcP (α κ : ℝ) (k j : ℕ) : ℝ :=
  if j ≤ k then -2 * chP ((pair α k).A - (pair α k).B) κ * ((pair α j).σ * shP (1 - (pair α j).A) κ)
  else if ∀ i, k ≤ i → i < j → ¬ SwitchP α i then
    -2 * chP ((pair α j).A - (pair α j).B) κ * ((pair α k).σ * shP (1 - (pair α k).A) κ) else 0

section
variable {α : ℝ}

theorem switchP_iff {j : ℕ} (hj : 1 ≤ j) : SwitchP α j ↔ (row α j).sw := by
  obtain ⟨-, e2, -, -, e5⟩ := pair_eq α j hj
  unfold SwitchP Step.sw Step.d; rw [e2, e5]

theorem rSrcP_eq (κ : ℝ) {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : rSrcP α κ k j = rs α κ k j := by
  obtain ⟨-, a2, a3, -, a5⟩ := pair_eq α k hk
  obtain ⟨-, b2, b3, -, b5⟩ := pair_eq α j hj
  unfold rSrcP rs Ms
  rw [a2, a3, a5, b2, b3, b5]
  by_cases h1 : j ≤ k
  · rw [ite_eq_left h1, ite_eq_left h1]; rfl
  · rw [ite_eq_right h1, ite_eq_right h1]
    have h2 : (∀ i, k ≤ i → i < j → ¬ SwitchP α i) ↔ SameRun α k j :=
      ⟨fun h => ⟨not_le.1 h1, fun i h3 h4 h5 => h i h3 h4 ((switchP_iff (hk.trans h3)).2 h5)⟩,
        fun h i h3 h4 h5 => h.2 i h3 h4 ((switchP_iff (hk.trans h3)).1 h5)⟩
    by_cases h3 : SameRun α k j
    · rw [ite_eq_left (h2.2 h3), ite_eq_left h3]; rfl
    · rw [ite_eq_right (fun h => h3 (h2.1 h)), ite_eq_right h3]

/-- **(4.30)** (08_easyplane.tex, l. 246-263 and 292-306), as Fourier multipliers at the real point κ, for one pair of dimension
D_k.  With r'_j as in `rSrcP`, N'_k = -σ_kS_{1-c_k}, m_j = 1 in an ordinary row and 2 in the last row, and
B'_j = r'_j/m_j + 1_{j=k}N'_k + 1_{j is the first row of the next run}M'_k, the source a^{(k)} = B' - 𝒦r' is -σ_k/C_{c_k} at
j = k, -σ_jC_{d_k}/(C_{c_j}C_{d_j}) at the interchanges j < k, and 0 otherwise. -/
theorem equation_4_30 (h0 : 0 < α) (h : α ≤ 1/2) (κ : ℝ) {k j : ℕ} (hk : 1 ≤ k) (hk2 : Reached α k) (hj : 1 ≤ j)
    (hj2 : Reached α j) :
    (rSrcP α κ k j / (if (pair α j).B < (pair α j).A then 1 else 2) +
        (if j = k then -(pair α k).σ * shP (1 - (pair α k).B) κ else 0) +
        (if k < j ∧ SwitchP α (j-1) ∧ (∀ i, k ≤ i → i < j-1 → ¬ SwitchP α i) then
          (pair α k).σ * shP (1 - (pair α k).A) κ else 0)) - KmulP α κ (rSrcP α κ k) j =
      if j = k then -(pair α k).σ / chP (pair α k).B κ
      else if j < k ∧ SwitchP α j then -(pair α j).σ * chP ((pair α k).A - (pair α k).B) κ /
        (chP (pair α j).B κ * chP ((pair α j).A - (pair α j).B) κ) else 0 := by
  have hL := isLen_len h0 h
  have hjN := (reached_iff h0 h j).1 hj2
  have p := planesource hL κ hk ((reached_iff h0 h k).1 hk2) hj hjN
  have hlt : (pair α j).B < (pair α j).A ↔ (j:ℕ∞) < len α := by
    rw [lt_iff_d hj]
    refine ⟨fun h3 => ?_, fun h3 => hL.d_pos j hj h3⟩
    by_contra h4
    exact h3.ne' (hL.last j (le_antisymm (not_lt.1 h4) hjN)).2
  have e1 : KmulP α κ (rSrcP α κ k) j = KF α (len α) κ (rs α κ k) j := by
    unfold KmulP KF
    rw [rSrcP_eq κ hk hj, rSrcP_eq κ hk (Nat.succ_pos j)]
    obtain ⟨-, b2, b3, -, b5⟩ := pair_eq α j hj
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · by_cases h3 : 2 ≤ j
      · rw [ite_eq_left h3, ite_eq_left h3, rSrcP_eq κ hk (by omega), b3, b5, (pair_eq α (j-1) (by omega)).2.2.1]; rfl
      · rw [ite_eq_right h3, ite_eq_right h3]
    · by_cases h3 : (j:ℕ∞) < len α
      · rw [ite_eq_left (hlt.2 h3), ite_eq_left h3, (pair_eq α (j+1) (Nat.succ_pos j)).2.2.2.2]; rfl
      · rw [ite_eq_right (fun h4 => h3 (hlt.1 h4)), ite_eq_right h3]
    · by_cases h3 : (row α j).sw
      · rw [ite_eq_left ((switchP_iff hj).2 h3), ite_eq_left h3, b2, b5]; rfl
      · rw [ite_eq_right (fun h4 => h3 ((switchP_iff hj).1 h4)), ite_eq_right h3]
  have e2 : (if (pair α j).B < (pair α j).A then (1:ℝ) else 2) = mr α j := by
    unfold mr
    by_cases h3 : (pair α j).B < (pair α j).A
    · rw [ite_eq_left h3, ite_eq_right ((lt_iff_d hj).1 h3).ne']
    · rw [ite_eq_right h3, ite_eq_left (hL.last j (le_antisymm (not_lt.1 fun h4 => h3 (hlt.2 h4)) hjN)).2]
  have e3 : (k < j ∧ SwitchP α (j-1) ∧ ∀ i, k ≤ i → i < j-1 → ¬ SwitchP α i) ↔ NextRun α k j := by
    constructor
    · rintro ⟨a1, a2, a3⟩
      exact ⟨a1, (switchP_iff (by omega)).1 a2, fun i h3 h4 h5 => a3 i h3 h4 ((switchP_iff (hk.trans h3)).2 h5)⟩
    · rintro ⟨a1, a2, a3⟩
      exact ⟨a1, (switchP_iff (by omega)).2 a2, fun i h3 h4 h5 => a3 i h3 h4 ((switchP_iff (hk.trans h3)).1 h5)⟩
  obtain ⟨-, a2, a3, -, a5⟩ := pair_eq α k hk
  obtain ⟨-, b2, b3, -, b5⟩ := pair_eq α j hj
  rw [e1, e2, rSrcP_eq κ hk hj]
  unfold bs Plane.as Ns Ms at p
  simp only [e3, switchP_iff hj, a2, a3, a5, b2, b3, b5]
  exact p

end

#print axioms equation_4_30
end XXZ.AnnalsGibbs.TBA.Main
end
