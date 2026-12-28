import StringsIX.VertLeft

/-! For actual open and twisted periodic Gibbs laws the vertical
difference estimate, the endpoint reflection and the local insertion
now suffice for all subsequent strict comparisons of Lemma 5.1. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane
open AnnalsGibbs.Inversion.Reorder.Fusion MeasureTheory MeasureTheory.Measure Filter
open scoped Topology
set_option maxHeartbeats 490000
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩

variable {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
  {ι : ℕ → Type} [∀ L, Fintype (ι L)]
  {μ : Measure ℝ} [NullSingletonClass μ] [IsProbabilityMeasure μ]
  {ν : Measure (AddCircle (2*Real.pi))} [ν.IsAddHaarMeasure]
  {J : ℕ → T → Point → ℝ}

namespace Family
variable {f : Family T ι} {S R : Sigma ι → ℂ → ℕ → ℂ}

theorem from_vertical (hS : f.Represents S) (hR : f.RepresentsRight R)
    (hs : f.Strips) (hq : ∀ᵐ z ∂μ.prod ν, f.Regular z)
    (hv : ∀ᵐ z ∂μ.prod ν, ∀ M, test f.e.α (M+2) z → f.Vertical S R J z M) :
    ∀ᵐ z ∂μ.prod ν, f.Results J z := by
  refine hS.results hs hq ?_
  have hn : ∀ᵐ z ∂μ.prod ν, z.1 ≠ 0 := quasiMeasurePreserving_fst.ae (μ.ae_ne 0)
  filter_upwards [hn,hq,hs.all hq,hv] with z hz hq' hi h
  refine left_of_integral (fun M ht => (h M ht).integral) ?_
  intro D hd ht u
  obtain ⟨M,rfl⟩ : ∃ M, D = M+2 := ⟨D-2,by omega⟩
  exact (h M ht).rate hi.1 hz hq' hS hR ht u

#print axioms from_vertical
end Family

namespace Table
variable (g : Table) (d : Schedule T) (t₀ : T) {e : Ends} {a φ : ℝ}

theorem open_vertical (h : g.Open e) (ha : 0 ≤ e.α)
    (hv : ∀ᵐ z ∂μ.prod ν, ∀ M, test e.α (M+2) z →
      (g.openSystem d t₀ e).Vertical (g.openValue e) (g.openRight e) J z M) :
    ∀ᵐ z ∂μ.prod ν, (g.openSystem d t₀ e).Results J z :=
  Family.from_vertical (g.open_represents d t₀ h) (g.open_right d t₀ h)
    (g.open_strips d t₀ h ha) (g.open_regular d t₀ h) hv

theorem periodic_vertical (h : g.Periodic a φ)
    (hv : ∀ᵐ z ∂μ.prod ν, ∀ M, test a (M+2) z →
      (g.periodicSystem d t₀ a φ).Vertical (g.periodicValue a φ) (g.periodicRight a φ) J z M) :
    ∀ᵐ z ∂μ.prod ν, (g.periodicSystem d t₀ a φ).Results J z :=
  Family.from_vertical (g.periodic_represents d t₀ h) (g.periodic_right d t₀ h)
    (g.periodic_strips d t₀ h) (g.periodic_regular d t₀ h) hv

#print axioms open_vertical
#print axioms periodic_vertical
end Table
end XXZ.StringsIX.Segment.Plane
end
