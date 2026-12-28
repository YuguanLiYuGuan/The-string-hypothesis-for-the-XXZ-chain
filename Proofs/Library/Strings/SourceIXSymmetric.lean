import StringsIX.SourceIXAppend

/-! Effect of restricting the tensor product to the symmetric subspace. The last input column vanishes by the degree bound. -/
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

def baseStep (e v : ℂ) (m : ℕ) (x y : Bool) :=
  step c e (v+m*c.eta 0) x y

def operation (e v : ℂ) (m k : ℕ) (f : ℕ → Fin c.s → ℂ) :=
  ∑ j ∈ range (m+1), blockEntry c e v m k j *ᵥ f j

def operation2 (e v : ℂ) (m k : ℕ) (b : Bool) (f : Bool → ℕ → Fin c.s → ℂ) :=
  operation c e v m k (fun j =>
    baseStep c e v m b false *ᵥ f false j + baseStep c e v m b true *ᵥ f true j)

theorem append_eval (hk : k ≤ m) (b : Bool) (f : ℕ → Fin c.s → ℂ) :
    operation c e v (m+1) (k+b.toNat) f =
    operation2 c e v m k b (fun x j => f (j+x.toNat)) := by
  unfold operation2 operation
  simp only [output c e v m k hk, Matrix.add_mulVec, sum_add_distrib,
    Bool.toNat_true,Bool.toNat_false,Nat.add_zero,baseStep, Matrix.mulVec_add,
    Matrix.mulVec_mulVec]
  congr 1
  · rw [sum_range_succ,outside c e v m k hk,Matrix.zero_mul,Matrix.zero_mulVec,add_zero]
  rw [sum_range_succ']
  simp

#print axioms append_eval
end XXZ.StringsIX.Highest.Join
end
