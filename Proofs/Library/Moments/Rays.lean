import Mathlib
import XXZ.Step33Real

/-! Excerpt of the v4.19 file `Step34Rays.lean`: `Mat`, `W`, `sign`, `sign_ne`, copied verbatim.
The compactified half-axis frames in the rest of that file belong to the paused route. -/
noncomputable section
open Matrix Finset
namespace XXZ.Step34
open Step33

variable {n : ℕ}
abbrev Mat (n : ℕ) := Matrix (Word n) (Word n) ℝ
def W (n : ℕ) : Mat n := diagonal (fun w => (domainWallCount w : ℝ))
def sign (s : Bool) : ℝ := if s then 1 else -1
theorem sign_ne (s : Bool) : sign s ≠ 0 := by cases s <;> norm_num [sign]

end XXZ.Step34
