import Bridge.Mean

/-!
Interface with StringsIX: (P1) and (3.14) for the joint eigenvectors of the finite chain, 0 ≤ Δ < 1.

StringsIX uses the spectral variable ζ' = ζ + iφ with φ ∈ {0,π}, the matrix level M + 1 = D - 1 and the scale rL.  At the point
w = ζ' - Dη its factors A, B, its denominator and its product are F_{0D}, F_{1,D+1}, h_0h_D and p_D.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bridge
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed)
open StringsIX.Resonance.Opp.General (stripFactor stripDen stripProduct scale)
open Step61.Site.Fusion.Spin.MetricForm

/-- The two kinds of ends: `per = true` is the periodic chain with the twist e^{-ib}, `per = false` the open chain with the ratios
b and g of the end fields. -/
def ends (per : Bool) (b g : ℝ) : Lim.Ends :=
  match per with
  | true => .per (Q.twist b) (twist_ne b)
  | false => .op b g

theorem ends_unit (per : Bool) (b g : ℝ) : Inv.UnitTwist (ends per b g) := by
  cases per
  · trivial
  · change ‖Q.twist b‖ = 1
    unfold Q.twist
    rw [Complex.norm_exp]
    simp

theorem ends_r (per : Bool) (b g : ℝ) (L : ℕ) : scale per L = (((ends per b g).r * L : ℕ) : ℝ) := by
  cases per
  · change 2 * (L:ℝ) = ((2 * L : ℕ) : ℝ)
    push_cast; ring
  · change (L:ℝ) = ((1 * L : ℕ) : ℝ)
    push_cast; ring

section Data
variable {per : Bool} {L N : ℕ} {t b g : ℝ} {V : Frame L N} {f : Values L N} {q : Coeff L N}

/-- The Baxter data of a joint eigenvector are those of Lemma 2.1. -/
theorem fixed_solves (h : Fixed per L N t b g V f q) (i : Sector L N) :
    Bax.Solves (ends per b g) Complex.sinh Complex.cosh (t * Complex.I) L (f i) (q i) := by
  have h1 : Differentiable ℂ (f i) := fun u => (h.analytic i u).differentiableAt
  have h2 := (h i).2
  cases per
  · exact solves_op h1 (by rw [mul_comm (t:ℂ) Complex.I]; exact h2)
  · exact solves_per (twist_ne b) h1 (by rw [mul_comm (t:ℂ) Complex.I]; exact h2)
end Data

section Strip
variable (per : Bool) (M L : ℕ) (t b g : ℝ) (τ : ℂ → ℂ) (ph : Bool) (ζ : ℂ)

theorem two_start : 2 * Inversion.Reorder.Fusion.Twisted.start M t (ζ + (Line.phase ph : ℂ) * Complex.I) =
    Inv.shiftD t (Line.phase ph) (M+2) ζ := by
  have h1 : Line.anisotropy t = t * Complex.I := rfl
  unfold Inversion.Reorder.Fusion.Twisted.start Inv.shiftD
  rw [h1]
  generalize Line.phase ph = p
  push_cast
  ring

theorem factor_eq (i : ℕ) : stripFactor per M L t b g τ i (ζ + (Line.phase ph : ℂ) * Complex.I) =
    Inv.fusedT (ends per b g) Complex.sinh Complex.cosh t L τ i (i + (M+2)) (Inv.shiftD t (Line.phase ph) (M+2) ζ) := by
  rw [← two_start]
  cases per
  · exact spec_op t b g L _ τ i (M+2)
  · exact spec_per t b L _ τ i (M+2)

theorem den_eq : stripDen per M L t b g (ζ + (Line.phase ph : ℂ) * Complex.I) =
    (ends per b g).h Complex.sinh Complex.cosh (t * Complex.I) L 0 (Inv.shiftD t (Line.phase ph) (M+2) ζ) *
      (ends per b g).h Complex.sinh Complex.cosh (t * Complex.I) L (M+2) (Inv.shiftD t (Line.phase ph) (M+2) ζ) := by
  rw [← two_start]
  cases per
  · change (Inversion.Reorder.Fusion.Ends.mk t b g).edge L _ 0 * (Inversion.Reorder.Fusion.Ends.mk t b g).edge L _ (M+2) = _
    rw [edge_op, edge_op]; rfl
  · change Inversion.Reorder.Fusion.Twisted.edge t b L _ 0 * Inversion.Reorder.Fusion.Twisted.edge t b L _ (M+2) = _
    rw [edge_per, edge_per]; rfl

theorem prod_eq : stripProduct per M L t b g τ (ζ + (Line.phase ph : ℂ) * Complex.I) =
    Inv.quot (fun w => (ends per b g).h Complex.sinh Complex.cosh (t * Complex.I) L 0 w *
        (ends per b g).h Complex.sinh Complex.cosh (t * Complex.I) L (M+2) w)
      (Inv.fusedT (ends per b g) Complex.sinh Complex.cosh t L τ 0 (M+2))
      (Inv.fusedT (ends per b g) Complex.sinh Complex.cosh t L τ 1 (M+2+1)) (Inv.shiftD t (Line.phase ph) (M+2) ζ) := by
  have h0 := factor_eq per M L t b g τ ph ζ 0
  have h1 := factor_eq per M L t b g τ ph ζ 1
  rw [zero_add] at h0
  rw [add_comm 1 (M+2)] at h1
  unfold Inv.quot
  dsimp only
  rw [← h0, ← h1, ← den_eq]
  cases per <;> rfl

theorem deriv_factor (i : ℕ) : deriv (stripFactor per M L t b g τ i) (ζ + (Line.phase ph : ℂ) * Complex.I) =
    deriv (Inv.fusedT (ends per b g) Complex.sinh Complex.cosh t L τ i (i + (M+2))) (Inv.shiftD t (Line.phase ph) (M+2) ζ) := by
  have h1 : stripFactor per M L t b g τ i = fun ζ' => Inv.fusedT (ends per b g) Complex.sinh Complex.cosh t L τ i (i + (M+2))
      (ζ' + -(((M+2:ℕ):ℂ) * (t * Complex.I))) := by
    funext ζ'
    have h2 := factor_eq per M L t b g τ ph (ζ' - (Line.phase ph : ℂ) * Complex.I) i
    rw [sub_add_cancel] at h2
    rw [h2]
    congr 1
    unfold Inv.shiftD
    push_cast
    ring
  rw [h1, deriv_comp_add_const]
  congr 1
  unfold Inv.shiftD
  push_cast
  ring

theorem diff_eq (s : ℝ) : StringsIX.SplitIX.difference s (stripFactor per M L t b g τ 0) (stripFactor per M L t b g τ 1)
      (stripDen per M L t b g) (ζ + (Line.phase ph : ℂ) * Complex.I) =
    Inv.wron (fun w => (ends per b g).h Complex.sinh Complex.cosh (t * Complex.I) L 0 w *
        (ends per b g).h Complex.sinh Complex.cosh (t * Complex.I) L (M+2) w)
      (Inv.fusedT (ends per b g) Complex.sinh Complex.cosh t L τ 0 (M+2))
      (Inv.fusedT (ends per b g) Complex.sinh Complex.cosh t L τ 1 (M+2+1)) (Inv.shiftD t (Line.phase ph) (M+2) ζ) /
        (2 * (s:ℂ)) := by
  have h0 := factor_eq per M L t b g τ ph ζ 0
  have h1 := factor_eq per M L t b g τ ph ζ 1
  have h2 := deriv_factor per M L t b g τ ph ζ 0
  have h3 := deriv_factor per M L t b g τ ph ζ 1
  rw [zero_add] at h0 h2
  rw [add_comm 1 (M+2)] at h1 h3
  unfold Inv.wron StringsIX.SplitIX.difference
  dsimp only
  rw [h0, h1, h2, h3, den_eq]
end Strip

theorem domain_iff (ph : Bool) (δ : ℝ) (ζ : ℂ) :
    ζ + (Line.phase ph : ℂ) * Complex.I ∈ Inversion.Reorder.Fusion.Twisted.domain ph δ ↔ ζ ∈ Inv.offLines δ {0} := by
  change (ζ + (Line.phase ph : ℂ) * Complex.I).re ≠ 0 ∧ |(ζ + (Line.phase ph : ℂ) * Complex.I).im - Line.phase ph| < δ ↔
    |ζ.im| < δ ∧ ζ.re ∉ ({0} : Set ℝ)
  simp [and_comm]

#print axioms fixed_solves
#print axioms prod_eq
#print axioms diff_eq
end XXZ.AnnalsGibbs.TBA.Bridge
end
