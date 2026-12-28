import AnnalsGibbs.GibbsOrder

/-! At a free cut each subchain acts on one set of physical spins.
The two embeddings are continuous unital ring homomorphisms with
commuting images. Apply NormedSpace.map_exp and exp_add_of_commute
from Mathlib/Analysis/Normed/Algebra/Exponential.lean (Apache 2.0). -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs
open Matrix Product
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 900000

variable {n d : ℕ}

def splitExponent (r : Bool) (K : Physical n) (T : Physical d) : Physical (n+d) :=
  join r K 1 + join r 1 T

def leftPart (r : Bool) (n d : ℕ) : Physical n →+* Physical (n+d) where
  toFun K := join r K 1
  map_one' := join_one r n d
  map_zero' := by ext i j; simp [join]
  map_add' A B := by ext i j; simp [join,add_mul]
  map_mul' A B := by rw [join_mul,one_mul]

def rightPart (r : Bool) (n d : ℕ) : Physical d →+* Physical (n+d) where
  toFun T := join r 1 T
  map_one' := join_one r n d
  map_zero' := by ext i j; simp [join]
  map_add' A B := by ext i j; simp [join,mul_add]
  map_mul' A B := by rw [join_mul,one_mul]

theorem left_continuous (r : Bool) (n d : ℕ) : Continuous (leftPart r n d) := by
  apply continuous_matrix
  intro i j
  exact (continuous_id.matrix_elem (first r n d i) (first r n d j)).mul continuous_const

theorem right_continuous (r : Bool) (n d : ℕ) : Continuous (rightPart r n d) := by
  apply continuous_matrix
  intro i j
  exact continuous_const.mul (continuous_id.matrix_elem (last r n d i) (last r n d j))

theorem exp_split (r : Bool) (K : Physical n) (T : Physical d) :
    NormedSpace.exp (splitExponent r K T) = join r (NormedSpace.exp K) (NormedSpace.exp T) := by
  let : NormedAlgebra ℚ (Physical n) := .restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ (Physical d) := .restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ (Physical (n+d)) := .restrictScalars ℚ ℂ _
  have hc : Commute (leftPart r n d K) (rightPart r n d T) := by
    change join r K (1 : Physical d) * join r (1 : Physical n) T =
      join r (1 : Physical n) T * join r K (1 : Physical d)
    rw [join_mul,join_mul,one_mul,mul_one,one_mul,mul_one]
  change NormedSpace.exp (leftPart r n d K + rightPart r n d T) = _
  rw [NormedSpace.exp_add_of_commute hc,
    ← NormedSpace.map_exp _ (left_continuous r n d),
    ← NormedSpace.map_exp _ (right_continuous r n d)]
  change join r (NormedSpace.exp K) (1 : Physical d) *
    join r (1 : Physical n) (NormedSpace.exp T) = _
  rw [join_mul,mul_one,one_mul]

theorem smul_split (r : Bool) (K : Physical n) (T : Physical d) (a : ℝ) :
    a • splitExponent r K T = splitExponent r (a • K) (a • T) := by
  ext i j
  simp only [splitExponent,join,of_apply,Matrix.smul_apply,Matrix.add_apply,
    smul_add,smul_mul_assoc,mul_smul_comm]

theorem half_split (r : Bool) (K : Physical n) (T : Physical d) :
    half (splitExponent r K T) = join r (half K) (half T) := by
  unfold half
  rw [smul_split,exp_split]

theorem neg_split (r : Bool) (K : Physical n) (T : Physical d) :
    -splitExponent r K T = splitExponent r (-K) (-T) := by
  simpa only [neg_one_smul] using smul_split r K T (-1)

#print axioms left_continuous
#print axioms right_continuous
#print axioms exp_split
#print axioms smul_split
#print axioms half_split
#print axioms neg_split
end XXZ.AnnalsGibbs.Gibbs
end
