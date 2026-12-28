import StringsIX.OppIXCutPass
import StringsIX.VarIXTranslate

/-! Increments of local matrices and their sum over all translates.
The first increment acts on a single site. Every subsequent increment
subtracts the shorter matrix extended by an identity on its right. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Product AnnalsGibbs.Gibbs.Centered
open Matrix Finset
set_option maxHeartbeats 510000

variable (F : (k : ℕ) → Physical (k+1))

def diffF (k : ℕ) : Physical (k+1) :=
  Nat.casesOn (motive:=fun k => Physical (k+1)) k (F 0)
    (fun m => F (m+1) - Product.join false (F m) (1:Physical 1))

def fullF (n : ℕ) : Physical n :=
  ∑ k : Fin n, ∑ i, translates false (diffF F) n k.val i

theorem diffF_zero : diffF F 0 = F 0 := rfl

theorem diffF_succ (k : ℕ) :
    diffF F (k+1) = F (k+1) - Product.join false (F k) (1:Physical 1) := rfl

theorem fullF_zero : fullF F 0 = 0 := by simp [fullF]

def atLength (n k : ℕ) : Physical n :=
  ∑ i, translates false F n k i

theorem atLength_self (n : ℕ) : atLength F n n = 0 := by
  let h : IsEmpty (Fin (n-n)) := by rw [Nat.sub_self]; infer_instance
  exact Finset.sum_eq_zero fun i _ => isEmptyElim i

theorem fullF_range (n : ℕ) :
    fullF F n = ∑ k ∈ range n, atLength (diffF F) n k :=
  Fin.sum_univ_eq_sum_range (atLength (diffF F) n) n

/-- Leftmost translate at a fixed total length n+1. -/
def firstF (n : ℕ) (k : Fin (n+1)) : Physical (n+1) :=
  translates false F (n+1) k.val ⟨0,by omega⟩

def prependId {n : ℕ} (A : Physical n) : Physical (n+1) :=
  transport (show 1+n=n+1 by omega) (Product.join false (1:Physical 1) A)

private theorem transport_sum {ι : Type} [Fintype ι] {n m : ℕ}
    (h : n=m) (A : ι → Physical n) :
    transport h (∑ i, A i) = ∑ i, transport h (A i) := by subst m; rfl

theorem prependId_sum {ι : Type} [Fintype ι] {n : ℕ} (A : ι → Physical n) :
    prependId (∑ i, A i) = ∑ i, prependId (A i) := by
  have h : Product.join false (1:Physical 1) (∑ i, A i) =
      ∑ i, Product.join false (1:Physical 1) (A i) := by
    ext x y
    simp only [Product.join,Matrix.of_apply,Matrix.sum_apply,Finset.mul_sum]
  simp only [prependId,h,transport_sum]

theorem prependId_zero (n : ℕ) : prependId (0:Physical n) = 0 := by
  have h : Product.join false (1:Physical 1) (0:Physical n) = 0 := by
    ext i j
    simp [Product.join]
  have he {n m : ℕ} (e : n=m) : transport e 0 = 0 := by subst m; rfl
  rw [prependId,h,he]

#print axioms XXZ.StringsIX.Resonance.Opp.diffF_zero
#print axioms XXZ.StringsIX.Resonance.Opp.diffF_succ
#print axioms XXZ.StringsIX.Resonance.Opp.fullF_zero
#print axioms XXZ.StringsIX.Resonance.Opp.fullF_range
#print axioms XXZ.StringsIX.Resonance.Opp.prependId_sum
end XXZ.StringsIX.Resonance.Opp
end
