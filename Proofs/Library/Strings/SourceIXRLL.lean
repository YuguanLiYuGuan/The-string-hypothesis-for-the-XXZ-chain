import StringsIX.SourceIXLocal
import AnnalsGibbs.ActionRTT

/-! Matrix-valued RLL on the extra site, without restrictions on the deformation or the spectral parameters. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Exchange
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Ends QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 185000

variable (c : Resonance.Model) {n : ℕ}


open Q.Generic.ABA
variable {ι : Type} [Fintype ι]

def relation (η z : ℂ) (P Q : Bool → Bool → Matrix ι ι ℂ) : Prop :=
  ∀ x y a b, (∑ i, ∑ j, R η z x y i j • (P i a * Q j b)) =
    ∑ i, ∑ j, R η z i j a b • (Q y j * P x i)

omit [Fintype ι] in
theorem by_entries (η z : ℂ) (a b : Bool) (w : Bool → Bool → Matrix ι ι ℂ) :
    (∑ i, ∑ j, R η z a b i j • w i j) =
      if a=b then sinh (z+η) • w a b
      else sinh z • w a b + sinh η • w b a := by
  cases a <;> cases b <;> simp [R,add_comm]

theorem transpose_R (η z : ℂ) (a b i j : Bool) :
    R η z i j a b = R η z a b i j := by
  cases a <;> cases b <;> cases i <;> cases j <;> simp [R]

theorem extra (e u v : ℂ) :
    relation (c.eta 0) (u-v) (step c e u) (step c e v) := by
  intro x y a b
  have h1 := by_entries (c.eta 0) (u-v) x y (fun i j => step c e u i a * step c e v j b)
  have h2 := by_entries (c.eta 0) (u-v) a b (fun i j => step c e v y j * step c e u x i)
  refine h1.trans ((entries c e u v x y a b).trans (h2.symm.trans ?_))
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    congrArg (· • (step c e v y j * step c e u x i)) (transpose_R (c.eta 0) (u-v) a b i j).symm

#print axioms by_entries
#print axioms transpose_R
#print axioms extra
end XXZ.StringsIX.Highest.Exchange
end
