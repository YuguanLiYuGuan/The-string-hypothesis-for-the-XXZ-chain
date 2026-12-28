import StringsIX.RatDifferentCompare

/-! Use the original indexing F_{ij}(δ) = Z_{j-i}(δ+(i+j)η).
The local regularity and nontriviality of the impurity functions are
inputs from the preceding lemma. Zb denotes differentiation with respect
to the paper's parameter b. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
variable {η : ℂ} {i j : ℤ} {d : ℕ}

def minor (Z : ℕ → ℂ → ℂ) (η : ℂ) (i j : ℤ) (z : ℂ) :=
  Z (j-i).toNat (z+((i+j:ℤ):ℂ)*η)

theorem minor_shift (Z : ℕ → ℂ → ℂ) (η z : ℂ) (i j : ℤ) :
    minor Z η i j (z + -(2*η)) = minor Z η (i-1) (j-1) z := by
  rw [minor,minor,show j-1-(i-1) = j-i by ring]
  congr 1
  push_cast
  ring

structure Impurity (η : ℂ) where
  Z : ℕ → ℂ → ℂ
  Zb : ℕ → ℂ → ℂ
  analytic : ∀ i j : ℤ, i ≤ j → i ≠ 0 → j ≠ 0 → AnalyticAt ℂ (minor Z η i j) 0
  analytic_b : ∀ i j : ℤ, i ≤ j → i ≠ 0 → j ≠ 0 → AnalyticAt ℂ (minor Zb η i j) 0
  nontrivial : ∀ i j : ℤ, i < j → i ≠ 0 → j ≠ 0 →
    ¬ ∀ᶠ z in 𝓝[≠] (0:ℂ), minor Z η i j z = 0

namespace Impurity

variable (I : Impurity η)

abbrev F (i j : ℤ) := minor I.Z η i j
abbrev Fb (i j : ℤ) := minor I.Zb η i j

theorem nonzero (hij : i < j) (hi : i ≠ 0) (hj : j ≠ 0) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), I.F i j z ≠ 0 :=
  (I.analytic i j hij.le hi hj).meromorphicAt.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (I.nontrivial i j hij hi hj)

/-- Only the positive dimensions enter the descent. -/
def form (g : ℂ → ℂ) (hg : MeromorphicAt g 0) (d : ℕ) : Form :=
  let k : ℤ := ↑(max d 1)
  have hk : 1 ≤ k := by unfold k;omega
  { A := I.F (-1) k
    B := I.F 1 k
    U := fun z => I.Fb (-1) k z + g z * I.F (-1) k z
    V := I.Fb 1 k
    mA := (I.analytic (-1) k (by omega) (by omega) (by omega)).meromorphicAt
    mB := (I.analytic 1 k (by omega) (by omega) (by omega)).meromorphicAt
    mU := (I.analytic_b (-1) k (by omega) (by omega) (by omega)).meromorphicAt.add
      (hg.mul (I.analytic (-1) k (by omega) (by omega) (by omega)).meromorphicAt)
    mV := (I.analytic_b 1 k (by omega) (by omega) (by omega)).meromorphicAt
    nz := I.nonzero (by omega) (by omega) (by omega) }

theorem shift_A (hg : MeromorphicAt g 0) (d : ℕ) (z : ℂ) :
    (I.form g hg (d+1)).A (z + -(2*η)) = I.F (-2) d z := by
  change I.F (-1) (↑(max (d+1) 1)) (z + -(2*η)) = _
  rw [max_eq_left (by omega : 1 ≤ d+1),F,minor_shift]
  norm_num

theorem shift_U (hg : MeromorphicAt g 0) (d : ℕ) (z : ℂ) :
    (I.form g hg (d+1)).U (z + -(2*η)) =
      I.Fb (-2) d z + g (z + -(2*η)) * I.F (-2) d z := by
  simp only [form,max_eq_left (by omega : 1 ≤ d+1),F,Fb,minor_shift]
  norm_num

theorem shift_B (hg : MeromorphicAt g 0) (d : ℕ) (z : ℂ) :
    (I.form g hg (d+1)).B (z + -(2*η)) = I.F 0 d z := by
  simp only [form,max_eq_left (by omega : 1 ≤ d+1),F,minor_shift]
  norm_num

theorem shift_V (hg : MeromorphicAt g 0) (d : ℕ) (z : ℂ) :
    (I.form g hg (d+1)).V (z + -(2*η)) = I.Fb 0 d z := by
  simp only [form,max_eq_left (by omega : 1 ≤ d+1),Fb,minor_shift]
  norm_num

end Impurity

#print axioms XXZ.AnnalsGibbs.Distinct.minor_shift
#print axioms XXZ.AnnalsGibbs.Distinct.Impurity.nonzero
#print axioms XXZ.AnnalsGibbs.Distinct.Impurity.shift_A
#print axioms XXZ.AnnalsGibbs.Distinct.Impurity.shift_U
#print axioms XXZ.AnnalsGibbs.Distinct.Impurity.shift_B
#print axioms XXZ.AnnalsGibbs.Distinct.Impurity.shift_V
end XXZ.AnnalsGibbs.Distinct
end
