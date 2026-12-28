import AnnalsGibbs.ThermalEnergy
import AnnalsGibbs.ShiftDecay
import AnnalsGibbs.BondResult
import AnnalsGibbs.TerminalControl

/-! The actual XXZ free-end estimates use no clustering assumption.
The spectral line hypotheses and compactness conditions are unchanged. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1700000
variable {n d : ℕ}

open Filter WithLp Inversion Inversion.Reorder
open scoped Topology MatrixOrder ComplexOrder
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.MetricForm.Line
open PassNorm ScalarQuotient

variable {T Z : Type} [TopologicalSpace T] [CompactSpace T]
  [TopologicalSpace Z] [CompactSpace Z] {M : ℕ}
  {coupling z Δ gL gR : Z → ℝ} {b : Bool} {a r y : T → ℝ}

theorem free_actual (hb : Continuous coupling) (hz : Continuous z) (hΔ : Continuous Δ) :
    ∃ C : ℝ, Free (fun t => root (freeExponent (coupling t) (z t) (Δ t))) C :=
  xxz_free hb hz hΔ (fun _ o k _ => xxz_decay _ _ _ o k)

theorem free_decay (hb : Continuous coupling) (hz : Continuous z) (hΔ : Continuous Δ)
    (ha : Continuous a) (hx : Continuous r) (hy : Continuous y)
    (h : ∀ t, Admissible (M+1) b (a t) (y t)) (hne : ∀ t, r t ≠ 0) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ t s (l d k : ℕ) (dir o : Bool) (i j : Coord (M+1)),
      let A := ScalarQuotient.entry (M+1) (anisotropy (a t))
        (point (M+1) b (a t) (r t) (y t)) (order o d) i j
      let R := root (freeExponent (coupling s) (z s) (Δ s))
      freeNorm R (insertAt dir l k A) + freeNorm R (insertAt dir l k A)ᴴ ≤
        B * Real.exp (-γ*d) :=
  xxz_interval hb hz hΔ ha hx hy h hne (fun _ o k _ => xxz_decay _ _ _ o k)

theorem free_decay_last {α : ℝ} {q : ℕ} (ha : (M+2:ℝ)*α = q*Real.pi)
    (hb : Continuous coupling) (hz : Continuous z) (hΔ : Continuous Δ)
    (hx : Continuous r) (hy : Continuous y)
    (h : ∀ t, Admissible (M+1) b α (y t)) (hne : ∀ t, r t ≠ 0) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ t s n o (i j : Fin (M+1)),
      let w := point (M+1) b α (r t) (y t)
      let A := ((Complex.sinh w)^n)⁻¹ • Pass.row M (anisotropy α) (w+anisotropy α) (order o n) i j
      let R := root (freeExponent (coupling s) (z s) (Δ s))
      freeNorm R A + freeNorm R Aᴴ ≤ B * Real.exp (-γ*n) :=
  xxz_terminal ha hb hz hΔ hx hy h hne (fun _ o k _ => xxz_decay _ _ _ o k)

#print axioms free_actual
#print axioms free_decay
#print axioms free_decay_last
end XXZ.AnnalsGibbs.Gibbs.Bond
end
