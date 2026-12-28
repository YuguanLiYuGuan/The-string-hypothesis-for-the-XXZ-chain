import StringsIX.RatDifferentColumn

/-! Write the recurrence with the spectral arguments of the quantum
transfer eigenvalues. The coefficients are indexed by subsets of
the thermal pairs. This statement uses no auxiliary coefficient ring. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
open Taylor
variable {W : Q.Weights} {n : ℕ} {i j : ℤ}

structure Transfer (W : Q.Weights) (n : ℕ) where
  q : ℕ → ℂ → Coeff n
  continuous : ∀ d S, Continuous (fun y => q d y S)
  zero : ∀ y, q 0 y = 0
  initial : ∀ y, q 1 y ∅ = (phi W (-y+W.η) * phi W (-y-W.η))^n
  three : ∀ D : ℕ, 1 ≤ D → ∀ y : ℂ, ∀ S : Finset (Fin n),
    (∑ U ∈ S.powerset, q D (y-W.η) U * q 2 (y+((D:ℂ)-1)*W.η) (S \ U)) =
      (∑ U ∈ S.powerset, q (D+1) y U * q 1 (y+((D:ℂ)-2)*W.η) (S \ U)) +
      (∑ U ∈ S.powerset, q (D-1) (y-2*W.η) U * q 1 (y+D*W.η) (S \ U))

namespace Transfer
variable (A : Transfer W n)

def F (z : ℂ) (i j : ℤ) := A.q (j-i).toNat (z+((i+j:ℤ):ℂ)*W.η)

theorem diagonal (z : ℂ) (i : ℤ) : A.F z i i = 0 := by simp [F,A.zero]

theorem adjacent (i : ℤ) (z : ℂ) :
    A.F z i (i+1) ∅ = pairFactor W i (i+1) z n := by
  rw [F,pair_eq_g (show i ≤ i+1 by omega)]
  simp only [add_sub_cancel_left,Int.toNat_one,Nat.cast_one,one_mul,A.initial]

theorem regular (i j : ℤ) (S : Finset (Fin n)) : Continuous (fun z => A.F z i j S) :=
  (A.continuous (j-i).toNat S).comp (continuous_id.add_const (((i+j:ℤ):ℂ)*W.η))

theorem step (z : ℂ) (i k : ℤ) (hik : i ≤ k) (S : Finset (Fin n)) :
    (∑ U ∈ S.powerset, A.F z i (k+1) U * A.F z k (k+1+1) (S \ U)) =
      (∑ U ∈ S.powerset, A.F z i (k+1+1) U * A.F z k (k+1) (S \ U)) +
      (∑ U ∈ S.powerset, A.F z i k U * A.F z (k+1) (k+1+1) (S \ U)) := by
  let D := (k+1-i).toNat
  let y := z+((i+k+1+1:ℤ):ℂ)*W.η
  have e : (D:ℂ) = (k:ℂ)+1-i := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ k+1-i)]
    simp only [Int.cast_sub,Int.cast_add,Int.cast_one]
  have a : A.F z i (k+1) = A.q D (y-W.η) := by
    rw [F];congr 1;unfold y;push_cast;ring
  have b : A.F z k (k+1+1) = A.q 2 (y+((D:ℂ)-1)*W.η) := by
    rw [F,e,show (k+1+1-k).toNat = 2 by omega];congr 1;unfold y;push_cast;ring
  have c : A.F z i (k+1+1) = A.q (D+1) y := by
    rw [F,show (k+1+1-i).toNat = D+1 by unfold D;omega];congr 1;unfold y;push_cast;ring
  have d : A.F z k (k+1) = A.q 1 (y+((D:ℂ)-2)*W.η) := by
    rw [F,e,show (k+1-k).toNat = 1 by omega];congr 1;unfold y;push_cast;ring
  have f : A.F z i k = A.q (D-1) (y-2*W.η) := by
    rw [F,show (k-i).toNat = D-1 by unfold D;omega];congr 1;unfold y;push_cast;ring
  have g : A.F z (k+1) (k+1+1) = A.q 1 (y+D*W.η) := by
    rw [F,e,show (k+1+1-(k+1)).toNat = 1 by omega];congr 1;unfold y;push_cast;ring
  simp only [a,b,c,d,f,g]
  exact A.three D (by unfold D;omega) y S
end Transfer

#print axioms XXZ.AnnalsGibbs.Distinct.Transfer.diagonal
#print axioms XXZ.AnnalsGibbs.Distinct.Transfer.adjacent
#print axioms XXZ.AnnalsGibbs.Distinct.Transfer.regular
#print axioms XXZ.AnnalsGibbs.Distinct.Transfer.step
end XXZ.AnnalsGibbs.Distinct
end
