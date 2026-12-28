import StringsIX.PathInitial
/-! Only the inversion estimate for the product is needed at the target. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open MeasureTheory MeasureTheory.Measure Filter
open scoped Topology
set_option maxHeartbeats 550000

variable {T : Type} {ι : ℕ → Type} [∀ L, Fintype (ι L)]
  {μ : Measure ℝ} [NullSingletonClass μ] {ν : Measure (AddCircle (2*Real.pi))}

namespace Family
variable (f : Family T ι)

def RepresentsRight (S : Sigma ι → ℂ → ℕ → ℂ) : Prop :=
  ∀ (z : Point), z.1 ≠ 0 → f.Regular z → ∀ t y D,
    S y (spectral z) D = B (f.Q t y z) (f.U y z) 0 D

end Family
namespace Table
variable (g : Table) (d : Schedule T) (t₀ : T) {e : Ends} {a φ : ℝ}

def openRight (e : Ends) (y : Sigma Index) (v : ℂ) (D : ℕ) :=
  e.spec y.1 (g.eigen y.1 y.2) v 1 D

def periodicRight (a φ : ℝ) (y : Sigma Index) (v : ℂ) (D : ℕ) :=
  Twisted.spec a φ y.1 (g.eigen y.1 y.2) v 1 D

theorem open_right (h : g.Open e) :
    (g.openSystem d t₀ e).RepresentsRight (g.openRight e) := by
  intro z hz hq t y D
  have hn := hq t y 0
  rw [start_zero] at hn
  have he := e.spec_eq (D:=D) (spectral_off hz) (h y.1 y.2).2.2.2.1
    (fun j _ => hn j) 1 D (by omega)
  rw [Nat.one_add] at he
  exact he

theorem periodic_right (h : g.Periodic a φ) :
    (g.periodicSystem d t₀ a φ).RepresentsRight (g.periodicRight a φ) := by
  intro z hz hq t y D
  have hn := hq t y 0
  rw [start_zero] at hn
  have he := Twisted.spec_eq (K:=D) (spectral_off hz) (h y.1 y.2).2.2.2.1
    (fun j _ => hn j) 1 D (by omega)
  rw [Nat.one_add] at he
  exact he

#print axioms XXZ.StringsIX.Segment.Plane.Table.open_right
#print axioms XXZ.StringsIX.Segment.Plane.Table.periodic_right
end Table
end XXZ.StringsIX.Segment.Plane
end
