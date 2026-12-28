import StringsIX.LineIXAnchor
import StringsIX.AllIXConclusion

/-! §6: identification of the physical spherical limit, conditional on
the computed jumps, the grid data and the terminal density. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Absolute
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 960000

open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Q.Generic
open Segment.Plane Prob Model MeasureTheory Selection Selection.Joint
open Resonance.Opp.General Resonance.Opp.Primitive
open scoped Classical
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "Cylinder" => Segment.Plane.Point
local notation "coord" => Segment.Plane.spectral
local notation "Root" => Selection.Point

variable {c : Model} {w : ℂ} {b z t : ℝ} {s p : ℕ}
  {ρ : FiniteMeasure (OnePoint ℂ)}

open Selection.Joint.Laplace
variable {ν : ℝ} {m : (L : ℕ) → Fin (L+1)}
local notation "Lst" => Route.last

variable {a g φ : ℝ} {G : Frames false c.t a g} {P : Frames true c.t φ 0}


open LineMeasures LineMeasures.Cylinder
variable {J : Type*} [Countable J]
  {u : J → Angle} {l : J → ℕ} {w : J → Measure Base}
  [∀ j, IsFiniteMeasure (w j)] {d : Angle}

theorem absent_model (x : Angle)
    (h : ∀ j, ∀ i : Fin (l j), x ≠ u j+(i.val+1) • d) :
    (Rows.model embed u d l w) (slice x) = 0 := by
  rw [Rows.model,Measure.sum_apply_of_countable]
  apply tsum_eq_zero_iff.mpr
  intro j
  rw [Rows.row,Measure.sum_apply_of_countable]
  apply tsum_eq_zero_iff.mpr
  intro i
  rw [Measure.map_apply (embed_meas _) (LineMeasures.Cylinder.measurable _)]
  have he : embed (u j+(i.val+1) • d) ⁻¹' slice x = ∅ := by
    ext r
    simp only [mem_preimage,embed_mem,h j i,notMem_empty]
  rw [he,measure_empty]

def first (c : Model) : Angle := ↑(Real.pi-c.t)
def inc (c : Model) : Angle := ↑(2*c.t)

theorem Common.rows {hs : c.strip} (h : Common hs ν b ρ)
    (hm : (∑' j, l j * w j univ) = ENNReal.ofReal ν)
    (hgrid : ∀ j, ∃ k : ℤ, u j = first c + k • mesh c.s)
    (h₀ : ∀ j, ∀ i : Fin (l j), first c ≠ u j+(i.val+1) • inc c)
    (h₁ : ∃ e : Bool, let z := if e then first c+mesh c.s else first c-mesh c.s
      (ρ : Measure (OnePoint ℂ)).restrict (slice z) =
        (Rows.model embed u (inc c) l w).restrict (slice z))
    (he : ∀ i : ℤ, Jump (ρ : Measure (OnePoint ℂ)) u l w (inc c) (first c+i • mesh c.s)) :
    (ρ : Measure (OnePoint ℂ)) = Rows.model embed u (inc c) l w := by
  have hν : (ρ : Measure (OnePoint ℂ)) univ = ENNReal.ofReal ν := by
    rw [← h.total]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  refine identify_rational c.hs hs.1 (hm.trans hν.symm) (first c) hgrid ?_ ?_ ?_ he
  · have ht := c.hs
    have hv : c.t = c.p*Real.pi/(c.s:ℝ) :=
      (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans c.hp)
    unfold inc
    rw [← hv]
  · exact (Measure.restrict_eq_zero.mpr h.anchor).trans
      (Measure.restrict_eq_zero.mpr (absent_model _ h₀)).symm
  · obtain ⟨e,h⟩ := h₁
    cases e
    · exact .inr h
    exact .inl h

#print axioms absent_model
#print axioms Common.rows
end XXZ.StringsIX.Resonance.Opp.Absolute
end
