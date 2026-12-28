import XXZ.PhaseThreeLocalPowers
import XXZ.Step37FirstOrder

/-! Step 61, fixed, §3. A bond matrix on the full half-filled sector. -/
noncomputable section
open Matrix Finset
namespace XXZ.Step61.Fixed
open Step33 Step34 Step36 Step37
variable {n : ℕ}

def bondMat (j : Fin (2*n-1)) (a b : ℝ) : Mat n :=
  Matrix.of fun s t => if fo_flip s j = s then 0 else
    if s = t then a else if fo_flip s j = t then b else 0

def odds (n : ℕ) := Finset.univ.filter fun j : Fin (2*n-1) => Odd j.val
def evens (n : ℕ) := Finset.univ.filter fun j : Fin (2*n-1) => Even j.val

def positiveBonds (J : Finset (Fin (2*n-1))) : Mat n := ∑ j ∈ J, bondMat j (1/2) 1
def physicalBonds (J : Finset (Fin (2*n-1))) : Mat n := ∑ j ∈ J, bondMat j (1/2) (-1)

end XXZ.Step61.Fixed
