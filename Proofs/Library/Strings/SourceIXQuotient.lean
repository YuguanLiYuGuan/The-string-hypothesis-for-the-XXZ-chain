import StringsIX.SourceIXExterior

/-! The action on the quotient, including the zero and top index in the convolution. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Join
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Ends QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 1100000

variable (c : Resonance.Model) {n : ℕ}


open Matrix

theorem quotient_eval (e v : ℂ) (m k : ℕ) (hk : k ≤ m)
    (f : Bool → ℕ → Fin c.s → ℂ) :
    operation2 c e v (m+1) k true f - operation2 c e v (m+1) (k+1) false f =
      detWeight c e (v+m*c.eta 0) • operation c e v m k
        (fun j => f true j - f false (j+1)) := by
  unfold operation2 operation
  rw [←sum_sub_distrib]
  calc
    _ = ∑ j ∈ range (m+1+1), (wedge c e v m k j true *ᵥ f true j +
          wedge c e v m k j false *ᵥ f false j) := by
      refine sum_congr rfl fun j _ => ?_
      simp only [wedge, Matrix.sub_mulVec, Matrix.mulVec_add,Matrix.mulVec_mulVec]
      abel
    _ = _ := by
      simp only [wedge_single c e v m k hk,sum_sub_distrib,Matrix.mulVec_sub,smul_sub,
        Finset.smul_sum]
      congr 1
      · rw [sum_range_succ,outside c e v m k hk,Matrix.zero_mulVec,smul_zero,add_zero]
      rw [sum_range_succ']
      simp

#print axioms quotient_eval
end XXZ.StringsIX.Highest.Join
end
