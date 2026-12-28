import Mathlib.Data.Int.Basic

/-! Nearest-neighbour paths on the integer line, counted by endpoint. -/

namespace XXZ.Paper93B.Walk

def W : ℕ → ℤ → ℕ
  | 0, r => if r = 0 then 1 else 0
  | t+1, r => W t (r-1) + W t (r+1)

end XXZ.Paper93B.Walk
