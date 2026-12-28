import InsPath
import InsBoundData

/-! The local Gibbs insertion for an interval of d positive length.
The neighbouring triples are the two exterior sites. Only the d−1
bonds strictly between the d sites can have nonzero total current. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass

variable {d : ℕ}

def bond (p : Sample d) (j : ℕ) : UnrestrictedRecord :=
  if j = 0 then .ofBalanced p.1.1.2.1
  else if h : j-1 < d-1 then p.2 ⟨j-1,h⟩ else .ofBalanced p.1.2.1

theorem bond_measurable (d j : ℕ) : Measurable (fun p : Sample d => bond p j) := by
  by_cases h : j = 0
  · simp only [bond,ite_eq_left h]
    exact UnrestrictedRecord.measurable_ofBalanced.comp measurable_fst.fst.snd.fst
  by_cases e : j-1 < d-1
  · simp only [bond,ite_eq_right h,dite_eq_left e]
    exact (measurable_pi_apply _).comp measurable_snd
  · simp only [bond,ite_eq_right h,dite_eq_right e]
    exact UnrestrictedRecord.measurable_ofBalanced.comp measurable_fst.snd.fst

def site (y : Bits d) (p : Sample d) (i : Fin d) : UnrestrictedRecord.Triple :=
  (bond p i.val, bond p (i.val+1), y i)

def node (y : Bits d) (p : Sample d) : ℕ → UnrestrictedRecord.Triple
  | 0 => UnrestrictedRecord.lift p.1.1
  | i+1 => if h : i < d then site y p ⟨i,h⟩ else UnrestrictedRecord.lift p.1.2

theorem site_measurable (y : Bits d) (i : Fin d) :
    Measurable (fun p => site y p i) :=
  (bond_measurable _ _).prodMk ((bond_measurable _ _).prodMk measurable_const)

theorem node_measurable (y : Bits d) (j : ℕ) :
    Measurable (fun p => node y p j) := by
  cases j with
  | zero => exact UnrestrictedRecord.lift_measurable.comp measurable_fst.fst
  | succ i =>
    by_cases h : i < d
    · simp only [node,dite_eq_left h]
      exact site_measurable _ _
    · simp only [node,dite_eq_right h]
      exact UnrestrictedRecord.lift_measurable.comp measurable_fst.snd

def good (y : Bits d) (p : Sample d) := ∀ i, UnrestrictedRecord.legal (site y p i)

theorem good_measurable (y : Bits d) :
    MeasurableSet {p | good y p} := by
  simp only [good,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    (site_measurable y i) UnrestrictedRecord.legal_measurable

/-- Off the allowed set use cost zero. On the allowed set this is
the integral of the squared occupation difference. -/
def edge (y : Bits d) (p : Sample d) (j : ℕ) : Icc (0:ℝ) 1 :=
  let s := node y p j
  let t := node y p (j+1)
  if h : UnrestrictedRecord.legal s ∧ UnrestrictedRecord.legal t then
    ⟨UnrestrictedRecord.interaction s t, UnrestrictedRecord.interaction_range h.1 h.2⟩
  else ⟨0,by simp⟩

theorem edge_measurable (y : Bits d) (j : ℕ) :
    Measurable (fun p => edge y p j) := by
  suffices h : Measurable (fun p => (edge y p j).val) from
    h.subtype_mk (h := fun p => (edge y p j).property)
  have h := ((node_measurable y j) UnrestrictedRecord.legal_measurable).inter
    ((node_measurable y (j+1)) UnrestrictedRecord.legal_measurable)
  have h' := UnrestrictedRecord.interaction_measurable.comp
    ((node_measurable y j).prodMk (node_measurable y (j+1)))
  have e (p : Sample d) : (edge y p j).val =
      if UnrestrictedRecord.legal (node y p j) ∧ UnrestrictedRecord.legal (node y p (j+1))
      then UnrestrictedRecord.interaction (node y p j) (node y p (j+1)) else 0 := by
    dsimp [edge]
    split <;> rfl
  simp only [e]
  exact Measurable.ite h h' measurable_const

def physical (d : ℕ) : Data d where
  allow y p := decide (good y p)
  output y p i := UnrestrictedRecord.terminal (site y p i)
  interaction y p i := edge y p i.val
  last y p := edge y p d
  allow_measurable y := by
    have e : (fun p => decide (good y p)) =
        (fun p => if good y p then true else false) := by
      funext p
      by_cases h : good y p <;> simp [h]
    rw [e]
    exact Measurable.ite (good_measurable y) measurable_const measurable_const
  output_measurable y := Measurable.of_eval fun i =>
    UnrestrictedRecord.terminal_measurable.comp (site_measurable y i)
  interaction_measurable y i := edge_measurable y i.val
  last_measurable y := edge_measurable y d

theorem edge_eq (y : Bits d) (p : Sample d) (j : ℕ)
    (hs : UnrestrictedRecord.legal (node y p j))
    (ht : UnrestrictedRecord.legal (node y p (j+1))) :
    (edge y p j).val =
      UnrestrictedRecord.interaction (node y p j) (node y p (j+1)) := by
  simp only [edge, dite_eq_left (And.intro hs ht)]

end XXZ.AnnalsGibbs.Original.Insertion
end
