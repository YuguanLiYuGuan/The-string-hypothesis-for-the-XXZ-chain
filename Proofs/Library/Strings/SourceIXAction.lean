import StringsIX.SourceIXReindex

/-! Normalization at y=0 is the existing column. All spectral parameters use the same transfer matrix normalization. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Exchange
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Ends QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 1100000

variable (c : Resonance.Model) {n : ℕ}


open Matrix Q.Generic.ABA ColumnTrace.Reindex
open Step61.Site.Fusion.Spin hiding localAction
variable {L : ℕ}

def offset (e : ℂ) := (c.w-e+c.eta 0)/2

def column (z : ℝ) (p : Param n) (y : ℂ) (w : Vec c n) : Vec c n := fun i =>
    ∑ j : Fin c.s, ∑ a : Bool, ∑ k : Bool, weight z a *
      ((c.scale p.1)⁻¹ * step c p.1 ((c.w-p.1-y)/2) a k i.1 j) *
      (ordered (weights c).s 1 (weights c).η
        (shifted (weights c) (ColumnTrace.shift (weights c) p.2) 1 y) (pairs n)
        (slot a.toNat (fun x => w (j,x))) k.toNat i.2 / normPair c n)

theorem at_zero (z : ℝ) (p : Param n) : column c z p 0 = joint c z p := by
  funext w i
  simp only [column,joint,half,sub_zero,Ends.actual]

theorem pull_column (d : Sites n ≃ Fin L) (z : ℝ) (p : Param n) (y : ℂ) (v : Vec c n) :
    take_bits c d (column c z p y v) =
    ((c.scale p.1)⁻¹ / normPair c n) •
    (full_matrix c ((pairs n).map d) (inhom c d p.2) p.1 (offset c p.1)
      (rapid c y) (weight z) *ᵥ take_bits c d v) := by
  funext r
  rcases r with ⟨i,j⟩
  rw [Pi.smul_apply,full_mul,smul_eq_mul]
  simp only [take_bits,column,Finset.mul_sum]
  refine sum_congr rfl fun h _ => sum_congr rfl fun a _ => sum_congr rfl fun k _ => ?_
  have h1 := congrFun (reindex_half c d p.2 y (fun x => v (h,x)) k a) j
  simp only [pull] at h1
  rw [h1,show pull d (fun x => v (h,x)) = (fun t => v (h,bits d t)) from rfl,show rapid c y + offset c p.1 = (c.w-p.1-y)/2 by unfold rapid offset;ring]
  ring

#print axioms at_zero
#print axioms pull_column
end XXZ.StringsIX.Highest.Exchange
end
