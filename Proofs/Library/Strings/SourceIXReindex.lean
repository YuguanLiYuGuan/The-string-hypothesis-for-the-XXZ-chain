import StringsIX.SourceIXColumn
import StringsIX.ImpCommute
import StringsIX.HighestIXCharge

/-! Pullback of the column on the ordered thermal sites. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Exchange
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Ends QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 1100000

variable (c : Resonance.Model) {n : ℕ}


open Matrix Q.Generic.ABA Singlet ColumnTrace.Reindex
open Step61.Site.Fusion.Spin hiding localAction

variable {ι : Type} [DecidableEq ι] {L : ℕ}

theorem one_column (d : ι ≃ Fin L) (l : List ι) (η u : ℂ) (θ : Fin L → ℂ)
    (w : SpinAmplitudes ι) (x a : Bool) :
    pull d (Step61.Site.Fusion.pass 1 η (fun i => u-θ (d i)) l
      (slot a.toNat w) x.toNat) =
    T (l.map d) η θ u x a *ᵥ pull d w := by
  rw [pass_vector]
  have hp (k l : ℕ) : pull d (slot k w l) = if l = k then pull d w else 0 := by
    funext s
    by_cases h : l=k <;> simp [pull,slot,h]
  cases a <;> simp [hp]

def take_bits (d : ι ≃ Fin L) (w : Fin c.s × (ι → Bool) → ℂ) :
    Fin c.s × Word L → ℂ := fun r => w (r.1, bits d r.2)

omit [DecidableEq ι] in
theorem faithful (d : ι ≃ Fin L) : Function.Injective (take_bits c d) := by
  intro x y h
  funext r
  have h0 : pull d (fun s => x (r.1,s)) = pull d (fun s => y (r.1,s)) :=
    funext fun i => congrFun h (r.1,i)
  exact congrFun (Reindex.injective d h0) r.2



def rapid (y : ℂ) := (-y-c.eta 0)/2
def inhom (d : Sites n ≃ Fin L) (b : Variables n) (j : Fin L) :=
  -(ColumnTrace.shift (weights c) b (d.symm j))/2

theorem reindex_half (d : Sites n ≃ Fin L) (b : Variables n) (y : ℂ)
    (v : Singlet.State n → ℂ) (k a : Bool) :
    pull d (ordered (weights c).s 1 (weights c).η
      (shifted (weights c) (ColumnTrace.shift (weights c) b) 1 y)
      (pairs n) (slot a.toNat v) k.toNat) =
    T ((pairs n).map d) (c.eta 0) (inhom c d b) (rapid c y) k a *ᵥ pull d v := by
  have hh := one_column d (pairs n) (c.eta 0) (rapid c y) (inhom c d b) v k a
  have he : (fun i => rapid c y - inhom c d b (d i)) =
      shifted (weights c) (ColumnTrace.shift (weights c) b) 1 y := by
    funext i
    simp only [rapid,inhom,shifted,Equiv.symm_apply_apply,shift_eta]
    push_cast
    ring
  rw [he] at hh
  rw [←hh,shift_eta]
  have heq (l : List (Sites n)) (f : Sites n → ℂ) (w : Aux (Sites n)) :
      ordered (weights c).s 1 (c.eta 0) f l w =
      Step61.Site.Fusion.pass 1 (c.eta 0) f l w := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [Step61.Site.Fusion.pass,←ih]
      rfl
  rw [heq]

#print axioms one_column
#print axioms faithful
#print axioms reindex_half
end XXZ.StringsIX.Highest.Exchange
end
