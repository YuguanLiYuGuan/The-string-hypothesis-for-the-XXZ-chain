import StringsIX.OppIXCutSite

/-! Differentiate at an arbitrary cut of a single physical pass.
The centering (n+k)d is the sum of nd in the sites before the cut
and kd in the sites after it. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Product
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm
open Matrix Finset
set_option maxHeartbeats 580000

variable {α ι : Type} [Fintype ι] [DecidableEq ι] {H : α → ℂ → Matrix ι ι ℂ}

theorem chainK_deriv_append (hH : Returns.Smooth H) (w v : List α) :
    derivM (chainK H (w++v)) =
      derivM (chainK H v) * chainK H w 0 + chainK H v 0 * derivM (chainK H w) := by
  rw [show chainK H (w++v) = fun z => chainK H v z * chainK H w z from
    funext (chainK_append H w v)]
  ext i j
  exact (Returns.mul_deriv (A:=chainK H v) (B:=chainK H w)
    (chainK_diff hH v) (chainK_diff hH w) i j).deriv

theorem chainError_append (hH : Returns.Smooth H) (d : ℂ) (w v : List α) :
    chainError H d (w++v) =
      chainK H v 0 * chainError H d w + chainError H d v * chainK H w 0 := by
  rw [chainError,chainK_deriv_append hH,chainK_append,List.length_append,chainError,
    chainError,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc]
  ext i j
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Nat.cast_add]
  ring

/-- The argument n is the number of sites processed first. -/
theorem error_split (M n k : ℕ) (η u G d : ℂ) (r : Bool) (i j : DoubleIndex M M) :
    Opp.error M (n+k) η u G d (Product.order r (n+k)) i j =
      (∑ a, Product.join r (Opp.error M n η u G d (Product.order r n) a j)
        (P M k η u G 0 r i a)) +
      (∑ a, Product.join r (P M n η u G 0 r a j)
        (Opp.error M k η u G d (Product.order r k) i a)) := by
  ext x y
  simp only [Matrix.add_apply,Matrix.sum_apply,Product.join,Matrix.of_apply,P_entry,error_entry]
  rw [path_join,chainError_append (localK_smooth M η u G),Matrix.add_apply,
    Matrix.mul_apply,Matrix.mul_apply]
  exact congrArg₂ (·+·) (sum_congr rfl fun _ _ => mul_comm _ _)
    (sum_congr rfl fun _ _ => mul_comm _ _)

theorem derivative_split (M n k : ℕ) (η u G : ℂ) (r : Bool) (i j : DoubleIndex M M) :
    derivM (fun z => P M (n+k) η u G z r i j) =
      (∑ a, Product.join r (derivM (fun z => P M n η u G z r a j)) (P M k η u G 0 r i a)) +
      (∑ a, Product.join r (P M n η u G 0 r a j) (derivM (fun z => P M k η u G z r i a))) := by
  simpa only [Opp.error,mul_zero,zero_smul,sub_zero,P] using error_split M n k η u G 0 r i j

#print axioms XXZ.StringsIX.Resonance.Opp.chainK_deriv_append
#print axioms XXZ.StringsIX.Resonance.Opp.chainError_append
#print axioms XXZ.StringsIX.Resonance.Opp.error_split
#print axioms XXZ.StringsIX.Resonance.Opp.derivative_split
end XXZ.StringsIX.Resonance.Opp
end
