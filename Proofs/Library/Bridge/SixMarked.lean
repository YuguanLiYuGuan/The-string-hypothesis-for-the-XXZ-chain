import AnnalsGibbs.ClaudeTBATruncL
import Bridge.SixPhase

/-!
The loss over the marked components of the common contours, 13b_precision.tex:237-250 and 319-323.

No string is taken from a marked component D.  The number m_U(D) of the strings of type U that are lost is at most the number of
the zeros of 1 + Ψ_U in D, and D lies in a disc of radius slightly larger than its diameter, which contains at most 4NM·radius + 1
zeros.  Since the marked components are at most εL in number and have the total diameter at most ε, the loss is O(εL).

Main results: `zeros_sum`, `marked_loss`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Set Filter Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Trunc
open XXZ.Step70.Angles

variable {U : Set ℂ} {σ N b₀ M ε : ℝ} {Ψ : ℂ → ℂ}

/-- The zeros of 1 + Ψ in finitely many bounded sets of total diameter at most ε are at most 8NMε + (number of the sets), if the
discs of radius 2ε about their points lie in the domain of Ψ. -/
theorem zeros_sum (hσ : σ * σ = 1) (hN : 0 < N) (hb : 0 < b₀) (hM : 0 ≤ M) (h : PhaseOn U σ N b₀ M Ψ) (hε : 0 < ε)
    (𝔐 : Finset (Set ℂ)) (h1 : ∑ D ∈ 𝔐, diam D ≤ ε) (h2 : ∀ D ∈ 𝔐, Bornology.IsBounded D ∧ ∀ z ∈ D, ball z (2*ε) ⊆ U) :
    ∑ D ∈ 𝔐, ({z ∈ D | 1 + Ψ z = 0}.ncard : ℝ) ≤ 8 * N * M * ε + 𝔐.card := by
  have hc : (0:ℝ) ≤ 𝔐.card := Nat.cast_nonneg _
  set s := ε / ((𝔐.card : ℝ) + 1) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ ε := div_le_self hε.le (by linarith)
  have hs2 : (𝔐.card : ℝ) * s ≤ ε := by
    rw [hs, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hNM : 0 ≤ 4 * N * M := by positivity
  have key : ∀ D ∈ 𝔐, ({z ∈ D | 1 + Ψ z = 0}.ncard : ℝ) ≤ 4 * N * M * (diam D + s) + 1 := by
    intro D hD
    obtain ⟨hDb, hDU⟩ := h2 D hD
    have hd : diam D ≤ ε := (Finset.single_le_sum (f := fun D : Set ℂ => diam D) (fun _ _ => diam_nonneg) hD).trans h1
    have hR : 0 < diam D + s := add_pos_of_nonneg_of_pos diam_nonneg hs0
    rcases D.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
    · have : {z ∈ (∅ : Set ℂ) | 1 + Ψ z = 0} = ∅ := by ext; simp
      rw [this, ncard_empty, Nat.cast_zero]
      positivity
    · have hBU : ball z₀ (diam D + s) ⊆ U := (ball_subset_ball (by linarith)).trans (hDU z₀ hz₀)
      obtain ⟨g1, g2⟩ := zeros_ball hσ hN hb hR (h.hol.mono hBU) (fun z hz => h.ne z (hBU hz)) (fun z hz => h.low z (hBU hz))
        fun z hz => h.up z (hBU hz)
      have g3 : {z ∈ D | 1 + Ψ z = 0} ⊆ {z ∈ ball z₀ (diam D + s) | 1 + Ψ z = 0} := fun z hz =>
        ⟨mem_ball.2 ((dist_le_diam_of_mem hDb hz.1 hz₀).trans_lt (by linarith)), hz.2⟩
      exact le_trans (by exact_mod_cast ncard_le_ncard g3 g1) g2
  calc ∑ D ∈ 𝔐, ({z ∈ D | 1 + Ψ z = 0}.ncard : ℝ) ≤ ∑ D ∈ 𝔐, (4 * N * M * (diam D + s) + 1) :=
        Finset.sum_le_sum key
    _ = 4 * N * M * (∑ D ∈ 𝔐, diam D + 𝔐.card * s) + 𝔐.card := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]; simp
    _ ≤ 4 * N * M * (2 * ε) + 𝔐.card := by gcongr; linarith
    _ = _ := by ring

/-- **The loss over the marked components**: numbers m(D) ≤ #{1 + Ψ = 0 in D} of strings over finitely many compact sets D of
total diameter at most ε add up to at most 8NMε + (number of the sets). -/
theorem marked_loss (hU : IsOpen U) (hσ : σ * σ = 1) (hN : 0 < N) (hb : 0 < b₀) (hM : 0 ≤ M) (h : PhaseOn U σ N b₀ M Ψ)
    (hε : 0 < ε) (𝔐 : Finset (Set ℂ)) (h1 : ∑ D ∈ 𝔐, diam D ≤ ε) (h2 : ∀ D ∈ 𝔐, IsCompact D ∧ ∀ z ∈ D, ball z (2*ε) ⊆ U)
    {m : Set ℂ → ℕ} (hm : ∀ D ∈ 𝔐, (m D : ℤ) ≤ Rouche.count (fun z => 1 + Ψ z) D) :
    ∑ D ∈ 𝔐, (m D : ℝ) ≤ 8 * N * M * ε + 𝔐.card := by
  refine (Finset.sum_le_sum fun D hD => ?_).trans
    (zeros_sum hσ hN hb hM h hε 𝔐 h1 fun D hD => ⟨(h2 D hD).1.isBounded, (h2 D hD).2⟩)
  obtain ⟨g1, g2⟩ := phase_simple hU hb h (D := D) fun z hz => (h2 D hD).2 z hz (mem_ball_self (by positivity))
  have g3 := hm D hD
  rw [(count_simple (h2 D hD).1 g1 g2).2] at g3
  exact_mod_cast g3

#print axioms zeros_sum
#print axioms marked_loss

end XXZ.AnnalsGibbs.TBA.Bridge.Six
