import Mathlib
import XXZ.Step34ModesGrid
import XXZ.Step34MomentMoves

/-! Number the two sine modes associated to each pair. -/
noncomputable section
namespace XXZ.Step34
open Modes Real
variable {n : ℕ}

def index (n : ℕ) (i : Fin n) (b : Bool) : ℕ :=
  if b then i.val+1 else 2*n-i.val

theorem index_pos (i : Fin n) (b : Bool) : 0 < index n i b := by
  unfold index
  split <;> omega

theorem index_lt (i : Fin n) (b : Bool) : index n i b < 2*n+1 := by
  unfold index
  split <;> omega

theorem index_inj {i j : Fin n} {b c : Bool} (eq : index n i b = index n j c) :
    i=j ∧ b=c := by
  cases b <;> cases c <;> simp [index] at eq ⊢ <;> omega

def angle (i : Fin n) : ℝ := phase (2*n+1) (i.val+1)

theorem cos_angle (i : Fin n) : cos (angle i) = cosine n i := by
  simp [angle,phase,cosine]

theorem index_phase (i : Fin n) (b : Bool) :
    phase (2*n+1) (index n i b) = if b then angle i else π-angle i := by
  cases b
  · change phase (2*n+1) (2*n-i.val) = π - phase (2*n+1) (i.val+1)
    rw [show 2*n-i.val = (2*n+1)-(i.val+1) by omega,phase_opp (by omega) (by omega)]
  · rfl

end XXZ.Step34
