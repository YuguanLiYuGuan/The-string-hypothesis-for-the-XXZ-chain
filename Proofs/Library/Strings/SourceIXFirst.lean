import StringsIX.SourceIXFusion
import XXZ.PhaseFourSiteFusionOne

/-! The lower two members of the hierarchy. In particular height one uses precisely the original fundamental operator. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Join
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Ends QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 1100000

variable (c : Resonance.Model) {n : ℕ}


open Matrix
open Step61.Site.Fusion.Spin hiding localAction
variable {ι : Type} [DecidableEq ι] (e v : ℂ) (u : ι → ℂ) (l : List ι)
  (x : ι → Bool) (z : ℂ) (w : Fin c.s → SpinAmplitudes ι)

theorem begin_zero (i : Fin c.s) :
    row c e v u l x 0 z w i = (l.map (sinh ∘ u)).prod * w i x := by
  have h : blockEntry c e v 0 0 0 = 1 := by
    change (if (0:ℕ)=0 then (1:Mat c.s) else 0) = _
    simp
  simp only [row,part,onOne,operation,Nat.zero_add,sum_range_one,h,Matrix.one_mulVec,pow_zero,
    one_mul,passOne,pass_zero,slot,eq_self,ite_true]

theorem block_first (b : Bool) (f : ℕ → Fin c.s → ℂ) :
    operation c e v 1 b.toNat f =
      step c e v b false *ᵥ f 0 + step c e v b true *ᵥ f 1 := by
  have h := append_eval c e v 0 0 (le_refl _) b f
  have h0 : blockEntry c e v 0 0 0 = 1 := by
    change (if (0:ℕ)=0 then (1:Mat c.s) else 0) = _
    simp
  simpa only [Nat.zero_add,operation2,operation,sum_range_one,h0,Matrix.one_mulVec,
    Bool.toNat_false,Bool.toNat_true,baseStep,Nat.cast_zero,zero_mul,add_zero] using h

theorem begin_one (i : Fin c.s) :
    row c e v u l x 1 z w i = fundamental c e v u l 0 z w i x := by
  have h (b : Bool) : part c e v u l x 1 b.toNat w i = attachStep c e v u l 0 b w i x := by
    unfold part onOne
    rw [block_first]
    simp only [attachStep,baseStep,indexAction,Pi.add_apply,Finset.sum_apply,
      Pi.smul_apply,mulVec,dotProduct,propagate,passOne,Bool.toNat_false,
      Bool.toNat_true,Nat.cast_zero,zero_mul,add_zero,smul_eq_mul]
  rw [row,sum_range_succ,sum_range_one]
  have h₀ := h false
  have h₁ := h true
  rw [Bool.toNat_false] at h₀
  rw [Bool.toNat_true] at h₁
  rw [h₀,h₁]
  simp [fundamental]

#print axioms begin_zero
#print axioms block_first
#print axioms begin_one
end XXZ.StringsIX.Highest.Join
end
