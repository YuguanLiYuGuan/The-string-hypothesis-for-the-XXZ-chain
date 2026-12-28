import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace XXZ.StringsIX.TraceLimit
open Complex Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 900000
variable {n k m : ℕ} {x y d C B r q p : ℝ} {t : ℂ} {f : ℂ → ℂ}
variable {Z A : ℕ → ℂ → ℂ}

open Finset
def total (f : ℕ → ℕ → ℂ) (n : ℕ) :=
  ∑ i ∈ range (n-1), f i (n-2-i)

theorem first (f : ℕ → ℕ → ℂ) (n : ℕ) :
    total f (n+2) - total f (n+1) =
      f n 0 + ∑ i ∈ range n, (f i (n-i) - f i (n-1-i)) := by
  unfold total
  rw [show n+2-1=n+1 by omega,show n+1-1=n by omega,show n+2-2=n by omega,
    show n+1-2=n-1 by omega,sum_range_succ,Nat.sub_self,sum_sub_distrib]
  ring

def cell (f : ℕ → ℕ → ℂ) (i j : ℕ) :=
  f (i+1) (j+1)-f (i+1) j-(f i (j+1)-f i j)

theorem mixed (f : ℕ → ℕ → ℂ) (n : ℕ) :
    total f (n+3) - total f (n+2) - (total f (n+2) - total f (n+1)) =
      (f (n+1) 0 - f n 0) + (f 0 (n+1)-f 0 n) +
        ∑ i ∈ range n, cell f i (n-1-i) := by
  rw [first f (n+1),first f n,sum_range_succ', Nat.sub_zero,Nat.sub_zero,Nat.add_sub_cancel]
  have he : ∑ i ∈ range n, cell f i (n-1-i) =
      ∑ i ∈ range n, ((f (i+1) (n+1-(i+1)) - f (i+1) (n-(i+1))) -
        (f i (n-i)-f i (n-1-i))) := by
    refine sum_congr rfl fun i hi => ?_
    have hv := mem_range.mp hi
    unfold cell
    rw [show n+1-(i+1) = n-1-i+1 by omega,show n-(i+1)=n-1-i by omega,
      show n-i=n-1-i+1 by omega]
  rw [he]
  simp only [sum_sub_distrib]
  ring

theorem total_le {f : ℕ → ℕ → ℂ}
    (hl : ∀ i j, n/2 ≤ i → ‖f (i+1) j - f i j‖ ≤ x)
    (hr : ∀ i j, n/2 ≤ j → ‖f i (j+1) - f i j‖ ≤ x) :
    ‖total f (n+3) - total f (n+2) - (total f (n+2) - total f (n+1))‖ ≤
      2*(n+1:ℝ)*x := by
  have hs (i : ℕ) (hi : i ∈ range n) : ‖cell f i (n-1-i)‖ ≤ x+x := by
    have hi' := mem_range.mp hi
    unfold cell
    by_cases h : n/2 ≤ n-1-i
    · exact (norm_sub_le _ _).trans (add_le_add (hr _ _ h) (hr _ _ h))
    have ht : n/2 ≤ i := by omega
    rw [show ∀ u v w z : ℂ, u-v-(w-z) = (u-w)-(v-z) by intros;ring]
    exact (norm_sub_le _ _).trans (add_le_add (hl _ _ ht) (hl _ _ ht))
  rw [mixed]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (hl _ _ (by omega)) (hr _ _ (by omega))))
    ((norm_sum_le _ _).trans (sum_le_sum hs))).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_range]
  exact le_of_eq (by ring)

#print axioms first
#print axioms mixed
#print axioms total_le
end XXZ.StringsIX.TraceLimit
end
