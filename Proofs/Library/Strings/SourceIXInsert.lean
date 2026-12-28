import StringsIX.SourceIXPairs
import StringsIX.SourceIXSlot

/-! Move the extra site through the thermal sites by linearity. No two operators on the same spin are interchanged. -/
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
open Inversion.Reorder.Fusion.Twisted (fresh_slot)
variable {ι : Type} [DecidableEq ι] (e v : ℂ) (u : ι → ℂ) (l : List ι)
  (m k : ℕ) (b : Bool) (w : Fin c.s → SpinAmplitudes ι)

def propagate (a : Bool) (i : Fin c.s) :=
  Step61.Site.Fusion.pass 1 (c.eta 0) (fun i => u i+m*c.eta 0) l (slot b.toNat (w i)) a.toNat

def attachStep :=
  indexAction c (baseStep c e v m b false) (propagate c u l m b w false) +
  indexAction c (baseStep c e v m b true) (propagate c u l m b w true)

theorem inserted (hl : l.Nodup) (x : ι → Bool) :
    term c e v u l x m k b w =
    part c e v u l x m k (attachStep c e v u l m b w) := by
  have h (d : Bool) :
      passTwo c m u l x (fun i => Spin.basis b k (w i)) d =
      Join.thermal c m k u l x (propagate c u l m b w d) := by
    funext j i
    rw [passTwo,old_new m (c.eta 0) u (fun i => u i+m*c.eta 0) (fun _ => rfl) l hl,
      oldPass, fresh_slot]
    rfl
  change operation2 c e v m k b (passTwo c m u l x (fun i => Spin.basis b k (w i))) =
    operation c e v m k (Join.thermal c m k u l x (attachStep c e v u l m b w))
  rw [operation2,attachStep,thermal_add]
  apply operation_ext
  intro j _
  rw [h,h,Pi.add_apply,thermal_matrix,thermal_matrix]

#print axioms inserted
end XXZ.StringsIX.Highest.Join
end
