import StringsIX.OppFluxSplit
import StringsIX.OppIXCutRecurrence
import StringsIX.OppIXVarMean

/-! The scalar component of the derivative of one pass.
At a cut after the first site, traceD_add gives the first response and
the shorter trace with a left identity. This is precisely the recurrence
for fullF, the finite sum of translates of all the response increments.
Interior supplies nonzero internal quantum integers for the projection.
The normalized pass also needs Spin.scalar to be nonzero. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Matrix Finset Product Product.ScalarQuotient
set_option maxHeartbeats 520000

variable {M : ℕ} {η u : ℂ}

theorem traceD_empty (hp : Interior M η) (u d : ℂ) : traceD hp u d 0 = 0 := by
  simp [traceD,columnD,derivPass,error_sum]

private theorem transport_traceD (hp : Interior M η) (u d : ℂ) {n m : ℕ} (h : n=m) :
    transport h (traceD hp u d n) = traceD hp u d m := by
  subst m
  rfl

private theorem transport_add {n m : ℕ} (h : n=m) (X Y : Physical n) :
    transport h (X+Y) = transport h X + transport h Y := by
  subst m
  rfl

theorem traceD_succ (hp : Interior M η) (hg : Spin.scalar M η u ≠ 0) (n : ℕ) :
    traceD hp u 0 (n+1) = prependId (traceD hp u 0 n) + response hp u n := by
  rw [←transport_traceD hp u 0 (Nat.add_comm 1 n),traceD_add hp hg 0 1 n,transport_add]
  exact add_comm _ _

theorem traceD_full (hp : Interior M η) (hg : Spin.scalar M η u ≠ 0) (n : ℕ) :
    traceD hp u 0 n = fullF (response hp u) n := by
  induction n with
  | zero => rw [traceD_empty,fullF_zero]
  | succ n ih =>
    rw [traceD_succ hp hg,ih]
    exact (fullF_succ (response hp u) n).symm

theorem traceD_block (hp : Interior M η) (hg : Spin.scalar M η u ≠ 0)
    (b w Δ : ℝ) (n : ℕ) :
    traceD hp u (Model.blockMean (diffF (response hp u)) b w Δ) n =
      Model.blockDifference false (diffF (response hp u)) b w Δ n := by
  rw [traceD_shift hp hg]
  exact congrArg (fun X : Physical n =>
    X - ((n:ℂ)*Model.blockMean (diffF (response hp u)) b w Δ) • 1) (traceD_full hp hg n)

#print axioms XXZ.StringsIX.Resonance.Opp.traceD_empty
#print axioms XXZ.StringsIX.Resonance.Opp.traceD_succ
#print axioms XXZ.StringsIX.Resonance.Opp.traceD_full
#print axioms XXZ.StringsIX.Resonance.Opp.traceD_block
end XXZ.StringsIX.Resonance.Opp
end
