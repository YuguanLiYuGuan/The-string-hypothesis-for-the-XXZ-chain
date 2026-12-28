import StringsIX.PathTransport
import StringsIX.PathThermal
import StringsIX.OpSegModels
import StringsIX.PathZeros

/-! Apply both strip estimates at the actual Baxter samples of the
finite Hamiltonian. The normalized product and terminal error are
then available at every shifted strict segment, simultaneously for
the entire path, off a single horizontal null set. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open Complex Filter MeasureTheory MeasureTheory.Measure
set_option maxHeartbeats 520000

theorem Window.off {a : ℝ} {M : ℕ} {w : ℂ} (h : Window a M w) : w.re ≠ 0 := by
  obtain ⟨_,_,hw,_⟩ := h
  exact hw.1

variable {T : Type}

namespace Table
variable (g : Table) (d : Schedule T) (t₀ : T) {e : Ends} {a φ : ℝ}

theorem open_strips (h : g.Open e) (ha : 0 ≤ e.α) :
    (g.openSystem d t₀ e).Strips := by
  constructor
  · intro t y v w i M n hv he
    obtain ⟨σ,hσ⟩ := int_shift n
    exact hσ.open_translation e hv he y.1 (M+2) (g.eigen y.1 y.2) (g.coeff y.1 y.2)
  · intro L v hv i
    exact e.edge_ne hv L i
  · intro M w hw
    obtain ⟨γ,hγ,hp⟩ := g.open_p d t₀ h ha hw
    refine ⟨γ,hγ,fun t => ?_⟩
    filter_upwards [hp t] with y hy hq
    have he := open_hyperbolic (i:=0) (D:=M+2) e hw.off (h y.1 y.2).2.2.2.1
      (fun j hj => by rw [Nat.zero_add]; exact hq j hj)
    rw [Nat.zero_add,show e.u w 0 = w by simp [Ends.u]] at he
    exact le_trans (le_of_eq (congrArg (fun z : ℂ => ‖z-1‖) he)) hy
  · intro M w hw k hk
    obtain ⟨γ,hγ,hp⟩ := (g.open_x d t₀ h ha hw hk).coefficient
      (show 0 ≤ 1+‖e.coeff w 0/e.coeff w (M+2)‖ by positivity)
    refine ⟨γ,hγ,fun t => ?_⟩
    filter_upwards [hp t] with y hy hq
    exact (open_corrections (M:=M) e hw.off hk (h y.1 y.2).2.2.2.1
      (fun j hj => hq j (by omega))).trans_le hy

theorem periodic_strips (h : g.Periodic a φ) :
    (g.periodicSystem d t₀ a φ).Strips := by
  constructor
  · intro t y v w i M n _ he
    obtain ⟨σ,hσ⟩ := int_shift n
    exact hσ.periodic_translation (a:=a) he φ y.1 (M+2) (g.eigen y.1 y.2) (g.coeff y.1 y.2)
  · intro L v hv i
    exact Twisted.edge_ne a φ hv L i
  · intro M w hw
    obtain ⟨γ,hγ,hp⟩ := g.periodic_p d t₀ h hw
    refine ⟨γ,hγ,fun t => ?_⟩
    filter_upwards [hp t] with y hy hq
    have he := periodic_hyperbolic (α:=a) (φ:=φ) (i:=0) (D:=M+2) hw.off
      (h y.1 y.2).2.2.2.1 (fun j hj => by rw [Nat.zero_add]; exact hq j hj)
    rw [Nat.zero_add,show (Twisted.grid a).u w 0 = w by simp [Ends.u]] at he
    exact le_trans (le_of_eq (congrArg (fun z : ℂ => ‖z-1‖) he)) hy
  · intro M w hw k hk
    obtain ⟨γ,hγ,hp⟩ := (g.periodic_x d t₀ h hw hk).coefficient
      (show (0:ℝ) ≤ 2 by norm_num)
    refine ⟨γ,hγ,fun t => ?_⟩
    filter_upwards [hp t] with y hy hq
    exact (periodic_corrections (a:=a) (φ:=φ) (M:=M) hw.off hk (h y.1 y.2).2.2.2.1
      (fun j hj => hq j (by omega))).trans_le hy

#print axioms XXZ.StringsIX.Segment.Plane.Table.open_strips
#print axioms XXZ.StringsIX.Segment.Plane.Table.periodic_strips
end Table

variable {μ : Measure ℝ} [NullSingletonClass μ]
  {ν : Measure (AddCircle (2*Real.pi))}
  {ι : ℕ → Type} [∀ L, Fintype (ι L)] {f : Family T ι}

theorem Family.Strips.all (hs : f.Strips) (hq : ∀ᵐ z ∂μ.prod ν, f.Regular z) :
    ∀ᵐ z ∂μ.prod ν, f.InversionAt z ∧
      ∀ N k : ℕ, 2 ≤ N → (N:ℝ)*f.e.α = k*Real.pi → f.TerminalAt N z := by
  have hz : ∀ᵐ z ∂μ.prod ν, z.1 ≠ 0 :=
    quasiMeasurePreserving_fst.ae (μ.ae_ne 0)
  filter_upwards [hq,hz] with z hq' hz'
  exact ⟨hs.inversion hz' hq',fun _ _ hN hk => hs.cycle hz' hq' hN hk⟩

variable [TopologicalSpace T] {t : T} {D N k : ℕ} {I : Point → ℝ}

theorem Family.Strips.along (hs : f.Strips) (hq : ∀ᵐ z ∂μ.prod ν, f.Regular z)
    (hr : ∀ᵐ z ∂μ.prod ν, f.Forward t D I z) :
    ∀ᵐ z ∂μ.prod ν, f.Along t D I z := by
  filter_upwards [hs.all hq,hr] with z hz hr'
  exact f.along_of_inversion hz.1 hr'

theorem Family.Strips.around (hs : f.Strips) (hq : ∀ᵐ z ∂μ.prod ν, f.Regular z)
    (hN : 2 ≤ N) (hk : (N:ℝ)*f.e.α = k*Real.pi)
    (hr : ∀ᵐ z ∂μ.prod ν, f.Forward t D I z) :
    ∀ᵐ z ∂μ.prod ν, f.Around t N D I z := by
  filter_upwards [hs.all hq,hr] with z hz hr'
  exact f.around_of_inversion hz.1 (hz.2 N k hN hk) hr'

#print axioms XXZ.StringsIX.Segment.Plane.Family.Strips.all
#print axioms XXZ.StringsIX.Segment.Plane.Family.Strips.along
#print axioms XXZ.StringsIX.Segment.Plane.Family.Strips.around
end XXZ.StringsIX.Segment.Plane
end
