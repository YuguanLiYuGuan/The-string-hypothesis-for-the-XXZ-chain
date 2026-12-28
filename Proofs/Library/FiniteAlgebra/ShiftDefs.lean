import XXZ.Step37Defs

/-! In step61_rank.md, §1, the displacement differs from the sum of
occupied positions by a fixed constant on this magnetization sector. -/
noncomputable section
open Polynomial
namespace XXZ.Step61.Fixed
open Step33 Step34 Step37

def location {n : ℕ} (s : Word n) : ℕ := posSum s

def opCoeff (n : ℕ) (x : ℝ) (j : ℕ) : Mat n :=
  (transferCoeff n j).map (eval₂RingHom (algebraMap ℚ ℝ) x)

end XXZ.Step61.Fixed
