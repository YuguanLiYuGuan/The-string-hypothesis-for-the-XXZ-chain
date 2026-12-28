import StringsIX.AssignIXExhaust
import StringsIX.AssignIXWidth
import StringsIX.AssignIXCapacity

/-! A finite physical layout may retain different intervals for different
types. It uses one rectangle for all occurrences of the same height. -/
noncomputable section
namespace XXZ.StringsIX.Assign
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set LineMeasures.Cylinder
open scoped Classical Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 790000
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "Sph" => OnePoint ℂ

variable {J : Type} {l : J → ℕ} {m : J → Measure Base}
    [∀ j, IsFiniteMeasure (m j)] {D : Set ℝ} {η ν factor : ℝ}
open XXZ.Annals.Matching XXZ.Annals.Matching.Layout LineMeasures
open XXZ.StringsIX.Resonance.Opp.Absolute
variable {u : J → Angle} {a : Angle} {F : Finset (J × ℤ)}

abbrev Slot (l : J → ℕ) (F : Finset (J × ℤ)) := Σ g : F, Fin (l g.1.1)
def level (u : J → Angle) (a : Angle) (l : J → ℕ) (F : Finset (J × ℤ))
    (i : Slot l F) := u i.1.val.1 + (i.2.val+1) • a
abbrev Heights (u : J → Angle) (a : Angle) (l : J → ℕ) (F : Finset (J × ℤ)) :=
  Set.range (level u a l F)
abbrev Bins (F : Finset (J × ℤ)) := Set.range (fun i : F => i.1.2)
abbrev Labels (u : J → Angle) (a : Angle) (l : J → ℕ) (F : Finset (J × ℤ)) :=
  (↥(Bins F)) × (↥(Heights u a l F))

def design (u : J → Angle) (a : Angle) (m : J → Measure Base)
    (D : Set ℝ) (η : ℝ) (hl : ∀ j, 0 < l j) (hf : 0 < factor) (F : Finset (J × ℤ)) :
    Layout F (Labels u a l F) where
  len g := l g.1.1
  pos g := hl _
  box g i := (⟨_,g,rfl⟩,⟨_,(⟨g,i⟩ : Slot l F),rfl⟩)
  mass g := quota m D η factor g.1
  nonneg g := mul_nonneg hf.le measureReal_nonneg

def binbox (D : Set ℝ) (η r : ℝ) (c : Labels u a l F) :=
  box (fun i : Bins F => cell D η i.val) (fun y : Heights u a l F => y.val) r c

theorem narrow (hd : IsOpen D) (he : 0 < η) (u : J → Angle) (a : Angle)
    (l : J → ℕ) (F : Finset (J × ℤ)) :
    ∃ r : ℝ, 0 < r ∧ r < η ∧ Boxes (binbox (u:=u) (a:=a) (l:=l) (F:=F) D η r) := by
  obtain ⟨r,hr,hs,hg⟩ := gap (fun y : Heights u a l F => y.val) Subtype.val_injective he
  exact ⟨r,hr,hs, boxes (fun i => cell_open hd _) (fun i j x hx hy =>
    Subtype.ext (cell_unique _ _ x hx hy)) hg⟩

theorem design_mass (u : J → Angle) (a : Angle) (m : J → Measure Base)
    (D : Set ℝ) (η : ℝ) (hl : ∀ j, 0 < l j) (hf : 0 < factor) (F : Finset (J × ℤ)) :
    (design u a m D η hl hf F).covered = ∑ g ∈ F, amount l m D η factor g := by
  rw [← F.sum_attach]
  rfl

#print axioms narrow
#print axioms design_mass
end XXZ.StringsIX.Assign
end
