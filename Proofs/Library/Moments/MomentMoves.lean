import Mathlib
import XXZ.Step34Moment

/-! A pair transfer determines its source and destination uniquely.
Both the full pair and the empty pair contribute zero free energy. -/
noncomputable section
open Finset
namespace XXZ.Step34
open Step33
variable {n : ℕ} {e : Pairing n} {w v : Word n} {a b : Fin n × Fin n}

def modeEnergy (e : Pairing n) (w : Word n) : ℝ :=
  -2 * signedSum e (cosine n) univ w

theorem Moves.diff (h : Moves e w v a) : a.1 ≠ a.2 := by
  intro he
  exact h.2.1 true (he ▸ h.1 true)

theorem Moves.removed (h : Moves e w v a) (c : Bool) : e (a.1,c) ∉ v.val := by
  cases c <;> simp [h.2.2,target,h.diff]

theorem Moves.added (h : Moves e w v a) (c : Bool) : e (a.2,c) ∈ v.val := by
  cases c <;> simp [h.2.2,target]

theorem Moves.same (h : Moves e w v a) {i : Fin n} (hi : i ≠ a.1) (hj : i ≠ a.2)
    (c : Bool) : e (i,c) ∈ v.val ↔ e (i,c) ∈ w.val := by
  simp [h.2.2,target,hi,hj]

theorem Moves.unique (ha : Moves e w v a) (hb : Moves e w v b) : a=b := by
  apply Prod.ext
  · by_contra h
    have ne : a.1 ≠ b.2 := fun eq => hb.2.1 true (eq ▸ ha.1 true)
    exact ha.removed true ((hb.same h ne true).mpr (ha.1 true))
  · by_contra h
    have ne : a.2 ≠ b.1 := fun eq => ha.2.1 true (eq.symm ▸ hb.1 true)
    exact ha.2.1 true ((hb.same ne h true).mp (ha.added true))

theorem exchange_at_move (h : Moves e w v a) (x : Fin n → ℝ) :
    exchange e x w v = -(8/(2*(n:ℝ)+1)) * (x a.1 * x a.2) := by
  have he : Neighbor e w v := ⟨a,h⟩
  rw [exchange,dif_pos he, Moves.unique he.choose_spec h]

theorem Moves.energy (h : Moves e w v a) : modeEnergy e w = modeEnergy e v := by
  unfold modeEnergy signedSum
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases hi : i = a.1
  · subst i
    simp [signTerm,h.1,h.removed]
  by_cases hj : i = a.2
  · subst i
    simp [signTerm,h.2.1,h.added]
  simp [signTerm,h.same hi hj]

theorem compression_zero {i j : Word n} (hne : modeEnergy e i ≠ modeEnergy e j) :
    compression e (cosine n) i j = 0 := by
  have h : ¬Neighbor e i j := fun ⟨_,hm⟩ => hne hm.energy
  have hij : i ≠ j := fun he => hne (congrArg _ he)
  simp [compression,hij,exchange,h]

end XXZ.Step34
