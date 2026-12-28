import StringsIX.HighestIXReverse

/-! A reversed column at field z is the original column at field -z. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Reversal
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 850000

variable {ι : Type} [DecidableEq ι] {n : ℕ}


theorem column_rev (W : Q.Weights) (z : ℝ) (ξ : ι → ℂ) (a : List ι) (m : ℕ) (y : ℂ)
    (w : SpinAmplitudes ι) (x : ι → Bool) :
    ColumnTrace.column W z ξ a m y (fun l => w (rev l)) x =
      ColumnTrace.column W (-z) ξ a m y w (rev x) := by
  simp only [ColumnTrace.column,action,Finset.mul_sum]
  apply sum_bij' (fun k _ => m-k) (fun k _ => m-k)
  · intro k hk;rw [mem_range];omega
  · intro k hk;rw [mem_range];omega
  · intro k hk;rw [mem_range] at hk;omega
  · intro k hk;rw [mem_range] at hk;omega
  intro k hk
  have h : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [reversed W.s W.η _ m k h _ a k h x,← mul_assoc,← mul_assoc]
  apply congrArg (· * _)
  rw [twist,twist,← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,
    Nat.cast_sub h,Complex.ofReal_neg]
  congr 1
  ring

theorem flip_amplitude (x : Singlet.State n) :
    Singlet.amplitude (rev x) = (-1:ℂ)^n * Singlet.amplitude x := by
  have he (i : Fin n) : Singlet.entry i (rev x) = (-1:ℂ) * Singlet.entry i x := by
    cases h : x (i,false) <;> cases g : x (i,true) <;>
      simp [Singlet.entry,rev,Singlet.sign,h,g]
  simp only [Singlet.amplitude,he,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

#print axioms column_rev
#print axioms flip_amplitude
end XXZ.StringsIX.Highest.Reversal
end
