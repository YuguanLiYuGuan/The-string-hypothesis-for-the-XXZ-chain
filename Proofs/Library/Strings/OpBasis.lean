import StringsIX.OpLines
import StringsIX.OpRemainder

/-! A single orthonormal basis in each sector works for both the
physical trigonometric transfer matrix and every fused auxiliary
dimension.  No energy or temperature is used in the basis choice. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.SineEnds
open Matrix Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy Filter WithLp
open Ends (Bases Values)
set_option maxHeartbeats 1100000

variable (e : SineEnds) {m : ℕ → ℕ}

def AllLevels (B : Bases m) (τ : Values m) : Prop :=
  e.Lines B τ ∧ (∀ᶠ L in atTop, ∀ i,
    reduced (Real.cosh e.t) e.plus e.minus 0 false L *ᵥ ofLp (liftVector (B L i)) =
      (e.meanEnergy (liftVector (B L i)) : ℂ) • ofLp (liftVector (B L i))) ∧
  ∀ L i, ∀ v : ℂ, Real.sin (2*v.im) ≠ 0 → ∀ n,
    op (e.pMatrix L n v) (liftVector (B L i)) =
      e.P L (n+2) (τ L i) v • liftVector (B L i)

theorem all_levels_of_lines {B : Bases m} {τ : Values m} (ht : 0 < e.t) (hB : e.Lines B τ) :
    e.AllLevels B τ := by
  refine ⟨hB,?_,fun L i _ hv _ => e.matrix_action hv (hB L i).1⟩
  filter_upwards [eventually_ge_atTop 2] with L hL i
  exact e.reduced_action ht hL (lift_unit (B L) i) (hB L i).1

theorem sine_all_levels (m : ℕ → ℕ) (ht : 0 < e.t) :
    ∃ B : Bases m, ∃ f : Values m, e.SineLines B f ∧
      e.AllLevels B (fun L i => rescale L (f L i)) := by
  obtain ⟨B,f,hB⟩ := e.sine_lines m
  exact ⟨B,f,hB,e.all_levels_of_lines ht (e.lines_scale hB)⟩

theorem all_levels (m : ℕ → ℕ) (ht : 0 < e.t) :
    ∃ B : Bases m, ∃ τ : Values m, e.AllLevels B τ := by
  obtain ⟨B,τ,hB⟩ := e.lines m
  exact ⟨B,τ,e.all_levels_of_lines ht hB⟩

theorem fused_action {B : Bases m} {τ : Values m} (hB : e.Lines B τ)
    (L : ℕ) (i : Sector L (m L)) {v : ℂ} (hv : Real.sin (2*v.im) ≠ 0) (j n : ℕ) :
    op (e.fused L v j n) (liftVector (B L i)) =
      e.spec L (τ L i) v j (n+1) • liftVector (B L i) :=
  e.fused_eigen hv (hB L i).1 j n (e.initial hv L j) (fun k _ => e.full_step hv L j k)

theorem physical_action {B : Bases m} {τ : Values m}
    (hr : e.AllLevels B τ) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) :
    ∀ᶠ L in atTop, ∀ i,
      hamiltonian J h (J*e.plus) (J*e.minus) (Real.cosh e.t) 0 false L *ᵥ
        (liftVector (B L i)).ofLp =
      (e.trueEnergy J h B L i : ℂ) • (liftVector (B L i)).ofLp := by
  filter_upwards [hr.2.1] with L hL i
  exact actual_action J h (J*e.plus) (J*e.minus) (Real.cosh e.t) 0 false hJ (B L) i
    (e.meanEnergy (liftVector (B L i))) (by simpa [hJ] using hL i)

theorem at_point {B : Bases m} {τ : Values m} (hB : e.AllLevels B τ)
    (L : ℕ) (i : Sector L (m L)) (M : ℕ) {x : ℝ} (y : ℝ) (hx : Real.sin x ≠ 0) :
    let v := Product.Sine.pt (M+1) e.t x y
    op (e.pMatrix L M v) (liftVector (B L i)) =
      e.P L (M+2) (τ L i) v • liftVector (B L i) ∧
    op ((e.data M (M+2) (M+2) v).normalizedProduct L) (liftVector (B L i)) =
      (e.P L (M+2) (τ L i) v - 1) • liftVector (B L i) :=
  ⟨hB.2.2 L i _ (e.point_ne _ y hx) M,
    e.remainder_action (e.point_ne _ y hx) (hB.1 L i).1⟩

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.SineEnds.sine_all_levels
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.SineEnds.all_levels
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.SineEnds.fused_action
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.SineEnds.physical_action
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.SineEnds.at_point
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.SineEnds
end
