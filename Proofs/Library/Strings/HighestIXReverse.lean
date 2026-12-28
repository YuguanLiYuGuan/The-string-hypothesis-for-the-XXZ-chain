import StringsIX.HighestIXRecover

/-! Simultaneous spin reversal and reversal of the auxiliary height.
This works for any of the three functions in the local weights. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Reversal
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 850000

variable {ι : Type} [DecidableEq ι] {n : ℕ}


def rev (x : ι → Bool) := fun i => !(x i)

theorem rev_update (x : ι → Bool) (i : ι) (v : Bool) :
    rev (Function.update x i v) = Function.update (rev x) i (!v) := by
  funext j; by_cases hj : j=i <;> simp [rev,hj]

theorem reversed (f : ℂ → ℂ) (η : ℂ) (u : ι → ℂ) (m k : ℕ) (hk : k ≤ m)
    (w : SpinAmplitudes ι) (a : List ι) (j : ℕ) (hj : j ≤ m) (x : ι → Bool) :
    ordered f m η u a (Spin.slot k (fun y => w (rev y))) j x =
      ordered f m η u a (Spin.slot (m-k) w) (m-j) (rev x) := by
  induction a generalizing j x with
  | nil =>
    have he : m-j=m-k ↔ j=k := by omega
    simp [ordered,Spin.slot,he]
  | cons i a ih =>
    change ColumnTrace.localAction f m η (u i) i
        (ordered f m η u a (Spin.slot k (fun y => w (rev y)))) j x =
      ColumnTrace.localAction f m η (u i) i
        (ordered f m η u a (Spin.slot (m-k) w)) (m-j) (rev x)
    have hr : rev x i = !(x i) := rfl
    simp only [ColumnTrace.localAction,hr,show m-(m-j)=j by omega,
      ih j hj x,show 0 < m-j ↔ j < m by omega, show m-j < m ↔ 0 < j by omega]
    cases h : x i
    · by_cases hl : 0 < j
      · simp [hl,ih (j-1) (by omega),rev_update,show m-(j-1)=m-j+1 by omega]
      simp [hl]
    by_cases hl : j < m
    · simp [hl,ih (j+1) (by omega),rev_update,show m-(j+1)=m-j-1 by omega]
    simp [hl]

#print axioms rev_update
#print axioms reversed
end XXZ.StringsIX.Highest.Reversal
end
