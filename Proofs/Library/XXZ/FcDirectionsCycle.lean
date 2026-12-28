import Mathlib.Basic.Complex.Basic

/-! Cycling a terminal block of shifts moves its first element to the
last site and reverses its sign. -/

namespace XXZ.Step37

def fcShiftCycle {N : ℕ} (p : Fin N) (θ : Fin N → ℂ) (j : Fin N) : ℂ :=
  if j < p then θ j else if h : j.val + 1 < N then θ ⟨j.val + 1, h⟩ else -θ p

end XXZ.Step37
