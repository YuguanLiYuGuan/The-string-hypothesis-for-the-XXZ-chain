import XXZ.PhaseThreeLocalPowers

/-! Step 61 fixed, §3. Count domain walls on bonds wholly inside the
middle interval of 3B sites. The bonds across its ends are excluded. -/

namespace XXZ.Step61.Fixed
open Step36

noncomputable def middleWallCount {n : ℕ} (s : Kept n) : ℕ :=
  ∑ j : Fin (2*n-1), if n - 2 * B n ≤ j.val ∧ j.val + 1 < n + B n then
    (if (left j ∈ s.val.val ↔ right j ∈ s.val.val) then 0 else 1) else 0

end XXZ.Step61.Fixed
