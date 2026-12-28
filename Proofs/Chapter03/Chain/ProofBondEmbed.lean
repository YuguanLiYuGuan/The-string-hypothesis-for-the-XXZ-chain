import ProofBond
import AnnalsGibbs.BondSplit
import StringsIX.ImpxIXGenerator

/-! A physical operator on the first N sites tensored with the identity
on the remaining sites. All site indices keep their original order. -/
noncomputable section
namespace XXZ.StringsIX.FiniteDifference.Bonds
open Finset Matrix
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Gibbs Gibbs.Bond XXZ.Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 750000

variable {N R K : ℕ}

def core (R N : ℕ) : Finset (Fin R) :=
  Finset.univ.filter fun i => i.val + 1 < N

private def withTail (D : ℕ) (e : N + D = R) (X : Product.Physical N) : Product.Physical R :=
  e ▸ leftPart false N D X

def embed (h : N ≤ R) (X : Product.Physical N) : Product.Physical R :=
  withTail (R-N) (Nat.add_sub_of_le h) X

theorem embed_add (h : N ≤ N+K) (X : Product.Physical N) :
    embed h X = leftPart false N K X := by
  have eq (D : ℕ) (e : N+D = N+K) : withTail D e X = leftPart false N K X := by
    have : D = K := by omega
    subst D
    rfl
  exact eq _ _

theorem embed_support (h : N ≤ R) (k l : ℕ) {X : Product.Physical N}
    (hX : supported (univ.filter fun i : Fin N => k ≤ i.val ∧ i.val ≤ k+l) X) :
    supported (univ.filter fun i : Fin R => k ≤ i.val ∧ i.val ≤ k+l) (embed h X) := by
  obtain ⟨K,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [embed_add]
  intro i hi
  by_cases hN : i.val < N
  · have hn : (⟨i.val,hN⟩ : Fin N) ∉ univ.filter (fun j => k ≤ j.val ∧ j.val ≤ k+l) := by
      simpa only [mem_filter,mem_univ,true_and] using hi
    have hx := hX _ hn
    intro a b
    have he : leftPart false N K (E N i.val a b) = E (N+K) i.val a b := by
      simpa only [leftStart,Bool.false_eq_true,ite_false,zero_add] using left_E false K hN a b
    rw [← he]
    exact (hx a b).map (leftPart false N K)
  exact Grid.Impurity.left_away (Nat.le_of_not_gt hN) i.isLt

theorem law_add (z : ℝ) (x : Bits (N+K)) :
    law (N+K) z x = law N z (Product.first false N K x) * law K z (Product.last false N K x) := by
  unfold law
  rw [Fin.prod_univ_add]
  simp [Product.first,Product.last,Product.order,words]
  rfl

theorem expected_left (z : ℝ) (K : ℕ) (X : Product.Physical N) :
    expected z (leftPart false N K X) = expected z X := by
  have hs : ∑ y, (law K z y : ℂ) = 1 := by
    rw [← Complex.ofReal_sum,law_sum,Complex.ofReal_one]
  calc
    _ = ∑ p : Bits N × Bits K, (law N z p.1 : ℂ) * X p.1 p.1 * (law K z p.2 : ℂ) := by
      rw [← (pieces false N K).sum_comp]
      unfold expected
      refine sum_congr rfl fun x _ => ?_
      rw [law_add z x,Complex.ofReal_mul]
      change _ * Product.join false X (1 : Product.Physical K) x x = _
      simp only [Product.join,of_apply,one_apply_eq,mul_one,pieces,Equiv.coe_fn_mk]
      ring
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum,hs,mul_one,expected]

theorem left_exp (K : ℕ) (X : Product.Physical N) :
    leftPart false N K (NormedSpace.exp X) = NormedSpace.exp (leftPart false N K X) := by
  let : NormedAlgebra ℚ (Product.Physical N) := .restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ (Product.Physical (N+K)) := .restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp _ (left_continuous false N K) X

#print axioms embed_support
#print axioms expected_left
#print axioms left_exp
end XXZ.StringsIX.FiniteDifference.Bonds
