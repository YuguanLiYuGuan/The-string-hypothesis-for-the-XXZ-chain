import StringsIX.SourceIXAction

/-! Preservation of the simple line at a general value of the variation. -/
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

theorem pull_smul (d : Sites n ≃ Fin L) (a : ℂ) (w : Vec c n) :
    take_bits c d (a • w) = a • take_bits c d w := by rfl

theorem linear_column (z : ℝ) (p : Param n) (y a : ℂ) (w : Vec c n) :
    column c z p y (a • w) = a • column c z p y w := by
  let d := Fintype.equivFin (Sites n)
  apply faithful c d
  rw [pull_column,pull_smul,pull_smul,pull_column,Matrix.mulVec_smul,smul_comm]

theorem commute_column (z : ℝ) (p : Param n) (y : ℂ) (w : Vec c n)
    (ha : sinh (rapid c 0-rapid c y+c.eta 0) ≠ 0)
    (h₀ : sinh (rapid c 0-rapid c y)^2-sinh (c.eta 0)^2 ≠ 0) :
    joint c z p (column c z p y w) = column c z p y (joint c z p w) := by
  let d := Fintype.equivFin (Sites n)
  have hl := (pairs_nodup n).map d.injective
  have hm := full_commute c ((pairs n).map d) (inhom c d p.2) hl
    p.1 (offset c p.1) (rapid c 0) (rapid c y) (weight z) ha h₀
  apply faithful c d
  rw [←at_zero]
  simp only [pull_column,Matrix.mulVec_smul,Matrix.mulVec_mulVec,hm.eq]

theorem selected {c : Resonance.Model} {z : ℝ} (a : Branch c z n) :
    ∀ᶠ p in 𝓝 0, ∀ y : ℂ, sinh (rapid c 0-rapid c y+c.eta 0) ≠ 0 →
       sinh (rapid c 0-rapid c y)^2-sinh (c.eta 0)^2 ≠ 0 →
       column c z p y (a.line p) =
        column c z p y (a.line p) (distinguished c n) • a.line p := by
  filter_upwards [a.selected] with p hp y hy hq
  apply hp.unique
  rw [commute_column c z p y _ hy hq]
  conv_lhs => rw [hp.eigen,linear_column]

#print axioms pull_smul
#print axioms linear_column
#print axioms commute_column
#print axioms selected
end XXZ.StringsIX.Highest.Exchange
end
