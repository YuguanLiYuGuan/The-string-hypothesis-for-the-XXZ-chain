import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Choose

/-! §6, proof of Theorem A in the full Gibbs ensemble. A single
integer k (for instance for exponent 1/(k+1)) must work for all
tolerances in an entire shrinking density window. -/
namespace XXZ.StringsIX.Ensemble
open Filter
open scoped Topology
variable {α : Type*} {S : ℕ → Set α}

theorem simultaneous (P : ℕ → ℝ → ℕ → α → Prop)
    (hne : ∀ L, (S L).Nonempty)
    (h : ∀ f : ℕ → α, (∀ L, f L ∈ S L) →
      ∃ k, ∀ ε > 0, ∀ᶠ L in atTop, P k ε L (f L)) :
    ∃ k, ∀ ε > 0, ∀ᶠ L in atTop, ∀ x ∈ S L, P k ε L x := by
  classical
  by_contra H
  have hbad (k : ℕ) : ∃ ε > 0, ∀ N : ℕ, ∃ L > N, ∃ x ∈ S L, ¬P k ε L x := by
    by_contra h'
    push Not at h'
    refine H ⟨k,fun ε hε => ?_⟩
    obtain ⟨N,hN⟩ := h' ε hε
    exact (eventually_gt_atTop N).mono fun L hL => hN L hL
  choose ε hε bad using hbad
  choose nextN ltNext badN using bad
  let u : ℕ → ℕ := Nat.rec 0 (fun n L => nextN n.unpair.1 L)
  have hu : StrictMono u := strictMono_nat_of_lt_succ (fun n => ltNext _ (u n))
  have hall (L : ℕ) : ∃ x ∈ S L, ∀ n : ℕ, u (n+1)=L → ¬P n.unpair.1 (ε n.unpair.1) L x := by
    by_cases ha : ∃ n : ℕ, u (n+1)=L
    · obtain ⟨n,rfl⟩ := ha
      obtain ⟨x,hx,hx'⟩ := badN n.unpair.1 (u n)
      refine ⟨x,hx,fun m hm => ?_⟩
      have he : m = n := Nat.succ.inj (hu.injective hm)
      exact he.symm ▸ hx'
    · exact ⟨(hne L).choose,(hne L).choose_spec, fun n hL => (ha ⟨n,hL⟩).elim⟩
  choose f hf hm using hall
  obtain ⟨k,hk⟩ := h f hf
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hk _ (hε k))
  have hmk := hm (u (Nat.pair k N+1)) (Nat.pair k N) rfl
  rw [Nat.unpair_pair] at hmk
  exact hmk (hN _ ((Nat.right_le_pair k N).trans ((Nat.le_succ _).trans (hu.id_le _))))

#print axioms simultaneous
end XXZ.StringsIX.Ensemble
