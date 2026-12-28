import StringsIX.OppTwoCuts
import StringsIX.OppIXCutIncrements

/-! A forward increment has a quotient segment of its full interior length. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic Step61.Site.Fusion.Spin.MetricForm
open Matrix Finset Product Product.ScalarQuotient Model
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 670000

variable {M n : ℕ} {η u : ℂ}


private theorem move_entry {m : ℕ} (e : m=n) (A : Physical m) (x y : Bits n) :
    transport e A x y = A (fun i => x (i.cast e)) (fun i => y (i.cast e)) := by
  subst n
  rfl

theorem step_response (hp : Interior M η) (u : ℂ) (n : ℕ) :
    diffF (response hp u) (n+1) =
    transport (Nat.add_comm 1 (n+1)) (∑ i, join false (columnD M η u 0 1 i)
      (rowT hp u (n+1) i - join false (rowT hp u n i) (1:Physical 1))) := by
  ext x y
  simp only [diffF_succ, response, rowT, Matrix.sub_apply, move_entry,
    Matrix.sum_apply, join, Matrix.of_apply, Finset.sum_mul, mul_sub,
    Finset.sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc]
  have h (z : Bits (n+1+1)) :
      Product.last false (n+1) 1 z = Product.last false n 1 (Product.last false 1 (n+1)
        (fun i => z (Fin.cast (Nat.add_comm 1 (n+1)) i))) := by
    funext a
    change z (a.natAdd (n+1)) = z (Fin.cast _ ((a.natAdd n).natAdd 1))
    congr 1
    apply Fin.ext
    simp only [Fin.val_cast,Fin.val_natAdd]
    omega
  rw [h x,h y]
  rfl

theorem step_response_full (hp : Interior M η) (hg : Spin.scalar M η u ≠ 0) (n : ℕ) :
    diffF (response hp u) (n+1) =
    transport (Nat.add_comm 1 (n+1)) (∑ i, join false (columnD M η u 0 1 i)
      (∑ a, join false (resid hp u n a i) (rowT hp u 1 a))) := by
  rw [step_response]
  simp_rw [rowT_add hp hg]

#print axioms step_response_full
end XXZ.StringsIX.Resonance.Opp
end
