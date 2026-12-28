import StringsIX.SourceIXSymmetric

/-! Extension by linearity and restriction to the relevant auxiliary heights. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Join
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Ends QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 1100000

variable (c : Resonance.Model) {n : ℕ}


open Matrix
variable (e v : ℂ) (m k : ℕ)

theorem operation_ext {f g : ℕ → Fin c.s → ℂ} (h : ∀ j ≤ m, f j = g j) :
    operation c e v m k f = operation c e v m k g := by
  refine sum_congr rfl fun j hj => ?_
  rw [h j (Nat.le_of_lt_succ (mem_range.mp hj))]

theorem operation_smul (t : ℂ) (f : ℕ → Fin c.s → ℂ) :
    operation c e v m k (fun j => t • f j) = t • operation c e v m k f := by
  simp only [operation,Matrix.mulVec_smul,Finset.smul_sum]

theorem operation2_ext {f g : Bool → ℕ → Fin c.s → ℂ} (b : Bool)
    (h : ∀ x j, j ≤ m → f x j = g x j) :
    operation2 c e v m k b f = operation2 c e v m k b g := by
  apply operation_ext
  intro j hj
  rw [h false j hj,h true j hj]

theorem operation2_add (b : Bool) (f g : Bool → ℕ → Fin c.s → ℂ) :
    operation2 c e v m k b (f+g) =
      operation2 c e v m k b f + operation2 c e v m k b g := by
  simp only [operation2,operation,Pi.add_apply,Matrix.mulVec_add]
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by abel)

#print axioms operation_ext
#print axioms operation_smul
#print axioms operation2_ext
#print axioms operation2_add
end XXZ.StringsIX.Highest.Join
end
