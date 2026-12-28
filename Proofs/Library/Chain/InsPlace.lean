import InsProduct
import InsAnswers

/-! Translate a matrix by p+1 sites. Only intervals contained in the
chain are used in the identities below. -/
noncomputable section
open MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass Gibbs.Bond
set_option maxHeartbeats 1600000

variable {d L : ℕ}
def placed (L p : ℕ) (X : Physical d) : Physical L :=
  Matrix.of fun y x =>
    if ∀ j : Fin L, j.val ≤ p ∨ p+d < j.val → x j = y j then
      X (spins d y p) (spins d x p) else 0

def conserving (X : Physical d) : Prop :=
  ∀ y x, X y x ≠ 0 →
    (∑ i, if x i then (1:ℤ) else 0) = ∑ i, if y i then (1:ℤ) else 0

def singleLaw (L p d : ℕ) : Law L := fun i =>
  if i.val ≤ p ∨ p+d ≤ i.val then bal else UnrestrictedRecord.law

def pairLaw (L p d u e : ℕ) : Law L := fun i =>
  if (i.val ≤ p ∨ p+d ≤ i.val) ∧ (i.val ≤ u ∨ u+e ≤ i.val) then bal
  else UnrestrictedRecord.law

instance singleFinite (p d : ℕ) (i : Fin L) : IsFiniteMeasure (singleLaw L p d i) := by
  unfold singleLaw
  split <;> infer_instance

instance pairFinite (p d u e : ℕ) (i : Fin L) : IsFiniteMeasure (pairLaw L p d u e i) := by
  unfold pairLaw
  split <;> infer_instance

end XXZ.AnnalsGibbs.Original.Insertion
end
