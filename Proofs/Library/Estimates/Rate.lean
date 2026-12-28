import Mathlib

/-! Excerpt of the v4.19 file `Step22Rate.lean`: its first four declarations, copied verbatim.
The rest of that file (`rate` and its estimates) is not used by the weighted count and its
import `Step22Region` is not ported. -/
noncomputable section
open Filter Real
open scoped Topology
namespace XXZ.Step22

def lengthR (n : ℕ) : ℝ := 2 * n
def states (n : ℕ) : ℝ := (2*n).choose n
theorem states_pos (n : ℕ) : 0 < states n := by
  unfold states
  exact_mod_cast Nat.choose_pos (show n ≤ 2*n by omega)

theorem length_tendsto : Tendsto lengthR atTop atTop :=
  tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2)

end XXZ.Step22
