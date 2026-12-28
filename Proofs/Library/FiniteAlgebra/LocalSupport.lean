import XXZ.PhaseThreeLocalDistance
import XXZ.PhaseThreeFixedChebyshev
import XXZ.PhaseThreeFixedRank
import XXZ.Step36SlaterEigen

/-! Step 61, fixed angle, §2. Track an arbitrary set of occupied or
unoccupied sites back through the adjacent exchanges which can contribute
to a nonzero coordinate of H^j e. -/

noncomputable section
open Matrix Finset
namespace XXZ.Step61.Fixed
open Step33 Step34 Step36

variable {n : ℕ}

/-- The shifted physical Hamiltonian, optionally scaled by μ. -/
def chain (n : ℕ) (μ Δ : ℝ) : Mat n := μ • (hopping n + Δ • W n)

def leftHoles (s : Word n) : Finset (Fin (2 * n)) :=
  s.valᶜ.filter (fun i => i.val < n - 2 * B n)

def rightParticles (s : Word n) : Finset (Fin (2 * n)) :=
  s.val.filter (fun i => n + B n ≤ i.val)

/-- In the half-filled sector the two end conditions specify the input
words of §1. In particular, the middle 3B sites then have B holes whenever
2B ≤ n. -/
def initial (s : Word n) : Prop :=
  (∀ i ∈ s.valᶜ, n - 2 * B n ≤ i.val) ∧ (∀ i ∈ s.val, i.val < n + B n)

def retained (s : Word n) : Prop :=
  ((leftHoles s).card : ℝ) ≤ η * n ∧ ((rightParticles s).card : ℝ) ≤ η * n

instance (s : Word n) : Decidable (retained s) := by unfold retained; infer_instance

private theorem predecessor {μ Δ : ℝ} {u : Word n → ℝ} {s : Word n}
    (hs : (chain n μ Δ *ᵥ u) s ≠ 0) :
    ∃ t, u t ≠ 0 ∧ (t = s ∨ ∃ j, t.val =
      s.val.map (Equiv.swap (left j) (right j)).toEmbedding) := by
  by_cases hu : u s = 0
  · have hh : (∑ j : Fin (2*n-1), (hop s j).elim 0 u) ≠ 0 := by
      intro hz
      apply hs
      rw [chain, smul_mulVec, add_mulVec, smul_mulVec, W]
      simp [mulVec_diagonal, hopping_mulVec, hu, hz]
    obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero hh
    have hne : ¬(left j ∈ s.val ↔ right j ∈ s.val) := by
      intro he
      simp [hop_none he] at hj
    obtain ⟨t, ht, htval⟩ := hop_some hne
    exact ⟨t, by simpa [ht] using hj, .inr ⟨j, htval⟩⟩
  · exact ⟨s, hu, .inl rfl⟩

/-- For any collection F of marked sites in the final word, take the same
marks back to the support of e. Each step increases their total coordinate
by at most one. The function f selects particles or holes. -/
theorem track_sites (f : Word n → Finset (Fin (2*n))) (p : Fin (2*n) → ℤ)
    (hf : ∀ s t : Word n, ∀ j : Fin (2*n-1),
      t.val = s.val.map (Equiv.swap (left j) (right j)).toEmbedding →
      f t = (f s).map (Equiv.swap (left j) (right j)).toEmbedding)
    (hp : ∀ j : Fin (2*n-1),
      p (left j) ≤ p (right j) + 1 ∧ p (right j) ≤ p (left j) + 1)
    {μ Δ : ℝ} {e : Word n → ℝ} {l : ℕ} {s : Word n}
    (hs : (chain n μ Δ ^ l *ᵥ e) s ≠ 0) {F : Finset (Fin (2*n))} (hF : F ⊆ f s) :
    ∃ (t : Word n) (G : Finset (Fin (2*n))), e t ≠ 0 ∧ G ⊆ f t ∧ G.card = F.card ∧
      ∑ i ∈ G, p i ≤ (∑ i ∈ F, p i) + l := by
  induction l generalizing s F with
  | zero =>
    rw [pow_zero, one_mulVec] at hs
    exact ⟨s, F, hs, hF, rfl, by simp⟩
  | succ l ih =>
    rw [pow_succ', ← mulVec_mulVec] at hs
    obtain ⟨t, ht, rfl | ⟨j, htval⟩⟩ := predecessor hs
    · obtain ⟨w, G, hw, hG, hc, hu⟩ := ih ht hF
      exact ⟨w, G, hw, hG, hc, by omega⟩
    · have hF' : F.map (Equiv.swap (left j) (right j)).toEmbedding ⊆ f t := by
        rw [hf s t j htval]
        exact Finset.map_subset_map.mpr hF
      obtain ⟨w, G, hw, hG, hc, hu⟩ := ih ht hF'
      have h := swap_sum_le F p (left j) (right j) (hp j).1 (hp j).2
      exact ⟨w, G, hw, hG, hc.trans (card_map _), by omega⟩

/-- Each outside region separately requires the square of the number of
arriving holes or particles in adjacent exchanges. -/
theorem outside_sq_le {μ Δ : ℝ} {e : Word n → ℝ}
    (he : ∀ s, e s ≠ 0 → initial s) {l : ℕ} {s : Word n}
    (hs : (chain n μ Δ ^ l *ᵥ e) s ≠ 0) :
    (leftHoles s).card ^ 2 ≤ l ∧ (rightParticles s).card ^ 2 ≤ l := by
  constructor
  · let p : Fin (2*n) → ℤ := fun i => i.val
    have hp : Function.Injective p := by
      intro i j hij
      exact Fin.ext (Int.ofNat_injective hij)
    obtain ⟨t, G, ht, hG, hc, hu⟩ := track_sites (fun s => s.valᶜ) p (by
      intro s t j h
      rw [h]
      ext i
      simp [Finset.mem_map_equiv]) (by
      intro j
      simp [p, left, right]; omega) hs (F := leftHoles s) (filter_subset _ _)
    have hl := displacement_sq p hp (F := leftHoles s) (G := G) (c := ((n - 2 * B n : ℕ) : ℤ))
      (fun i hi => by unfold p; exact_mod_cast (mem_filter.mp hi).2)
      (fun i hi => by unfold p; exact_mod_cast (he t ht).1 i (hG hi)) hc
    have : ((leftHoles s).card : ℤ) ^ 2 ≤ l := by linarith
    exact_mod_cast this
  · let p : Fin (2*n) → ℤ := fun i => -(i.val : ℤ)
    have hp : Function.Injective p := by
      intro i j hij
      exact Fin.ext (Int.ofNat_injective (neg_injective hij))
    obtain ⟨t, G, ht, hG, hc, hu⟩ := track_sites (fun s => s.val) p
      (fun _ _ _ h => h) (by
        intro j
        simp [p, left, right]) hs (F := rightParticles s) (filter_subset _ _)
    have hl := displacement_sq p hp (F := rightParticles s) (G := G) (c := 1 - (n + B n : ℤ))
      (fun i hi => by
        have := (mem_filter.mp hi).2
        unfold p
        omega)
      (fun i hi => by
        have := (he t ht).2 i (hG hi)
        unfold p
        omega) hc
    have : ((rightParticles s).card : ℤ) ^ 2 ≤ l := by linarith
    exact_mod_cast this

theorem retained_of_ne {μ Δ : ℝ} {e : Word n → ℝ}
    (he : ∀ s, e s ≠ 0 → initial s) {l : ℕ} (hl : l ≤ m n) {s : Word n}
    (hs : (chain n μ Δ ^ l *ᵥ e) s ≠ 0) : retained s := by
  have hf : (m n : ℝ) ≤ η ^ 2 * (n : ℝ) ^ 2 := Nat.floor_le (by positivity)
  rw [← mul_pow] at hf
  have hb (a : ℕ) (h : a ^ 2 ≤ l) : (a : ℝ) ≤ η * n := by
    apply le_of_sq_le_sq _ (by unfold η; positivity)
    exact le_trans (by exact_mod_cast h.trans hl) hf
  obtain ⟨h₁, h₂⟩ := outside_sq_le he hs
  exact ⟨hb _ h₁, hb _ h₂⟩

end XXZ.Step61.Fixed
