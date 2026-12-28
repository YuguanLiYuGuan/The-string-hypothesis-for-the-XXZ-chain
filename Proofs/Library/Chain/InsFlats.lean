import InsBox
import InsTrack
import InsWord
import ExteriorBalance

/-! Free ends, terminal bits and the positive weight at fixed order. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace XXZ.AnnalsGibbs.Original.UnrestrictedRecord
open Step61.Site.Fusion.Spin.Pass
variable {L k : ℕ}

def records (B : Fin L → UnrestrictedRecord) : ℕ → UnrestrictedRecord
  | 0 => vacuum
  | m+1 => if h : m < L then B ⟨m,h⟩ else vacuum

@[simp] theorem records_zero (B : Fin L → UnrestrictedRecord) : records B 0 = vacuum := rfl

@[simp] theorem records_succ (B : Fin L → UnrestrictedRecord) (i : Fin L) :
    records B (i.val+1) = B i := by simp [records, i.isLt]

theorem records_measurable (L m : ℕ) :
    Measurable (fun B : Fin L → UnrestrictedRecord => records B m) := by
  cases m with
  | zero => exact measurable_const
  | succ m =>
    by_cases h : m < L
    · simp only [records, dite_eq_left h]
      exact measurable_pi_apply _
    · simp only [records, dite_eq_right h]
      exact measurable_const

theorem recordSite_measurable (x : Bits L) (i : Fin L) :
    Measurable (fun B : Fin L → UnrestrictedRecord => recordSite x (records B) i) :=
  (records_measurable L _).prodMk ((records_measurable L _).prodMk measurable_const)

def Accept (x y : Bits L) (B : Fin L → UnrestrictedRecord) :=
  records B L = vacuum ∧
    ∀ i, legal (recordSite y (records B) i) ∧ terminal (recordSite y (records B) i) = x i

theorem accept_measurable (x y : Bits L) : MeasurableSet {B | Accept x y B} := by
  simp only [Accept, Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.inter ((records_measurable L L) (measurableSet_singleton _)) ?_
  refine MeasurableSet.iInter fun i => MeasurableSet.inter ?_ ?_
  · exact (recordSite_measurable y i) legal_measurable
  · exact (terminal_measurable.comp (recordSite_measurable y i)) (measurableSet_singleton _)

theorem wall_measurable (y : Bits L) (i : Fin L) :
    Measurable (fun B : Fin L → UnrestrictedRecord => wallCost y (records B) i) := by
  by_cases h : i.val + 1 < L
  · simpa only [wallCost, dite_eq_left h, Function.comp_def, Function.uncurry]
      using interaction_measurable.comp
        ((recordSite_measurable y i).prodMk (recordSite_measurable y ⟨i.val+1,h⟩))
  · simp [wallCost,h]

def exponentOn (b z Δ : ℝ) (y : Bits L) (B : Fin L → UnrestrictedRecord) :=
  z * ((∑ i, occupation y i) - (L:ℝ)/2) - b * Δ * ∑ i, wallCost y (records B) i

theorem exponent_measurable (b z Δ : ℝ) (y : Bits L) :
    Measurable (exponentOn b z Δ y) :=
  measurable_const.sub (measurable_const.mul
    (Finset.measurable_fun_sum Finset.univ (fun i _ => wall_measurable y i)))

def count (B : Fin L → UnrestrictedRecord) := ∑ i, (B i).events.length

theorem count_measurable (L : ℕ) : Measurable (count (L := L)) :=
  Finset.measurable_fun_sum Finset.univ fun i _ => length_measurable.comp (measurable_pi_apply i)

def density (b z Δ : ℝ) (k : ℕ) (x y : Bits L) (B : Fin L → UnrestrictedRecord) : ℝ≥0∞ :=
  if count B = k ∧ Accept x y B then
    ENNReal.ofReal (|b|^k * Real.exp (exponentOn b z Δ y B))
  else 0

theorem density_measurable (b z Δ : ℝ) (k : ℕ) (x y : Bits L) :
    Measurable (density b z Δ k x y) :=
  Measurable.ite (((count_measurable L) (measurableSet_singleton k)).inter (accept_measurable x y))
    (measurable_const.mul (exponent_measurable b z Δ y).exp).ennreal_ofReal measurable_const

theorem vacuum_iff (B : UnrestrictedRecord) : B = vacuum ↔ B.events = [] := by
  constructor
  · rintro rfl
    rfl
  · cases B
    simp [vacuum,ofBalanced,empty]

end XXZ.AnnalsGibbs.Original.UnrestrictedRecord
end
