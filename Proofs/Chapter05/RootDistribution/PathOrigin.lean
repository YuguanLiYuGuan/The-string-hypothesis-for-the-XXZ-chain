import Original56.PathPoint
import Bridge.StepsAngleTay
import Bridge.ThmA

/-!
The mean d_D and the function I_D at b = z = 0 (09_segments.tex:108-121).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original.Sel
open Bridge Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Frame Coeff Fixed)
open Gibbs.Bond (pressure)
open XXZ.StringsIX (Prob.Weights Prob.large)
open XXZ.StringsIX.Resonance.Opp
open XXZ.StringsIX.Resonance.Model (BergamaschiChen linkTemperature linkTemperature_pos)
open XXZ.StringsIX.Segment.Plane (Schedule Index spectral)
open Step61.Site.Fusion.Spin.MetricForm
open Product.ScalarQuotient (Interior)

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩


theorem start_re (M : ℕ) (t : ℝ) (ph : Bool) (ζ : ℂ) :
    (Inversion.Reorder.Fusion.Twisted.start M t (ζ + (Line.phase ph : ℂ) * Complex.I)).re = ζ.re / 2 := by
  simp [Inversion.Reorder.Fusion.Twisted.start, Line.anisotropy]

theorem dMean_origin_trace {M : ℕ} {t : ℝ} (ph : Bool) (h : Interior (M+1) (Line.anisotropy t)) {ζ : ℂ} (hζ : ζ.re ≠ 0) :
    dMean M t ph 0 0 ζ = StringsIX.Segment.Plane.Origin.insertion (M+1) (Line.anisotropy t)
      (Inversion.Reorder.Fusion.Twisted.start M t (ζ + (Line.phase ph : ℂ) * Complex.I)) := by
  unfold dMean
  rw [dite_eq_left h]
  exact centre_origin h (General.scalar_ne (by rw [start_re]; exact div_ne_zero hζ two_ne_zero) _ _) _

theorem dMean_origin_det {M : ℕ} {t : ℝ} (ph : Bool) (h : Interior (M+1) (Line.anisotropy t)) {χ ζ : ℂ} (hχ : χ ≠ 0)
    (hζ : ζ.re ≠ 0) :
    dMean M t ph 0 0 ζ =
      logDeriv (fun v => (BulkTrace.mat (M+1) (Line.anisotropy t) χ v).det) (ζ + (Line.phase ph : ℂ) * Complex.I) /
        (2 * ((M+2 : ℕ) : ℂ)) -
      logDeriv (BulkTrace.g (M+1) (Line.anisotropy t) χ) (ζ + (Line.phase ph : ℂ) * Complex.I) / 2 := by
  have e : Inversion.Reorder.Fusion.Twisted.start M t (ζ + (Line.phase ph : ℂ) * Complex.I) =
      BulkTrace.base (M+1) (Line.anisotropy t) (ζ + (Line.phase ph : ℂ) * Complex.I) := by
    unfold Inversion.Reorder.Fusion.Twisted.start BulkTrace.base; push_cast; ring
  have h2 := response_log (ζ := ζ + (Line.phase ph : ℂ) * Complex.I) h hχ
    (by rw [← e]; exact General.scalar_ne (by rw [start_re]; exact div_ne_zero hζ two_ne_zero) _ _) (Real.cos t)
  rw [show (2 * (((M+1 : ℕ) : ℂ) + 1)) = 2 * ((M+2 : ℕ) : ℂ) by push_cast; ring] at h2
  unfold dMean
  rw [dite_eq_left h, ← h2, ← e]
  rfl

theorem coth_int (u : ℂ) (n : ℤ) : Complex.cosh (u + n * (π * Complex.I)) / Complex.sinh (u + n * (π * Complex.I)) =
    Complex.cosh u / Complex.sinh u := by
  obtain ⟨c, hc, h⟩ := zshift (f := fun b : Bool => cond b Complex.sinh Complex.cosh) (ε := -1) (u := π * Complex.I)
    (by norm_num) (fun b w => by
      cases b
      · change Complex.cosh (w + π * Complex.I) = -1 * Complex.cosh w; rw [Bax.ch_pi, neg_one_mul]
      · change Complex.sinh (w + π * Complex.I) = -1 * Complex.sinh w; rw [Bax.sh_pi, neg_one_mul]) n
  have a1 : Complex.sinh (u + n * (π * Complex.I)) = c * Complex.sinh u := h true u
  have a2 : Complex.cosh (u + n * (π * Complex.I)) = c * Complex.cosh u := h false u
  rw [a1, a2, mul_div_mul_left _ _ (ne_of_sq hc)]

theorem edge_logDeriv (t φ : ℝ) (D : ℕ) (c ζ : ℂ) : logDeriv (fun ζ : ℂ => Complex.sinh (shiftD t φ D ζ / 2 + c)) ζ =
    Complex.cosh (shiftD t φ D ζ / 2 + c) / Complex.sinh (shiftD t φ D ζ / 2 + c) / 2 := by
  have h : HasDerivAt (fun ζ : ℂ => shiftD t φ D ζ / 2 + c) (1/2) ζ := by
    unfold shiftD
    exact (((hasDerivAt_id' ζ).add_const _).div_const 2).add_const c
  rw [logDeriv_apply, show deriv (fun ζ : ℂ => Complex.sinh (shiftD t φ D ζ / 2 + c)) ζ =
    Complex.cosh (shiftD t φ D ζ / 2 + c) * (1/2) from h.csinh.deriv]
  ring

theorem edge_logs (α : ℝ) (j : ℕ) (x y : ℝ) :
    Real.log ‖Inv.edge0 Complex.sinh (π*α) (Ang.phD α j) (dimR α j) (x + y * Complex.I)‖ = Ang.edgeH α 0 (Ang.wP α j (x, y)) ∧
    Real.log ‖Inv.edgeD Complex.sinh (π*α) (Ang.phD α j) (dimR α j) (x + y * Complex.I)‖ =
      Ang.edgeH α (dimR α j) (Ang.wP α j (x, y)) := by
  have e : shiftD (π*α) (Ang.phD α j) (dimR α j) ((x:ℂ) + y * Complex.I) = Ang.wP α j (x, y) := Inv.shiftD_wP α j (x, y)
  unfold Inv.edge0 Inv.edgeD Ang.edgeH
  rw [e, Nat.cast_zero, zero_mul, add_zero]
  exact ⟨rfl, rfl⟩

section Origin
variable {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α)
include h0 h1 hj hj2

/-- 09_segments.tex:108-118: d_D = (coth u_D - coth u_0)/(4D) at b = z = 0. -/
theorem dMean_origin {ζ : ℂ} (hζ : ζ.re ≠ 0) :
    dMean (dimR α j - 2) (π*α) (parityD α j) 0 0 ζ =
      (logDeriv (Inv.edgeD Complex.sinh (π*α) (Ang.phD α j) (dimR α j)) ζ -
        logDeriv (Inv.edge0 Complex.sinh (π*α) (Ang.phD α j) (dimR α j)) ζ) / (2 * (dimR α j : ℂ)) := by
  obtain ⟨M, hM, hp, -⟩ := row_conditions h0 h1 hj hj2
  obtain ⟨k, hk⟩ := phase_parity α j
  have hi : Interior (M+1) (Line.anisotropy (π*α)) := StringsIX.SplitIX.interior_of_strip hp
  obtain ⟨v, hv⟩ : ∃ v, v = Inversion.Reorder.Fusion.Twisted.start M (π*α) (ζ + (Line.phase (parityD α j) : ℂ) * Complex.I) :=
    ⟨_, rfl⟩
  have hre : v.re ≠ 0 := by rw [hv, start_re]; exact div_ne_zero hζ two_ne_zero
  have e0 : shiftD (π*α) (Ang.phD α j) (dimR α j) ζ / 2 = v + k * (π * Complex.I) := by
    rw [hv, hM, hk]
    unfold shiftD Inversion.Reorder.Fusion.Twisted.start Line.anisotropy
    push_cast; ring
  have e1 : shiftD (π*α) (Ang.phD α j) (dimR α j) ζ / 2 + dimR α j * ((π*α : ℝ) * Complex.I) =
      StringsIX.Segment.Plane.Origin.endpoint (M+1) (Line.anisotropy (π*α)) v + k * (π * Complex.I) := by
    rw [e0, hM]
    unfold StringsIX.Segment.Plane.Origin.endpoint Line.anisotropy
    push_cast; ring
  have a1 : logDeriv (Inv.edgeD Complex.sinh (π*α) (Ang.phD α j) (dimR α j)) ζ =
      Complex.cosh (StringsIX.Segment.Plane.Origin.endpoint (M+1) (Line.anisotropy (π*α)) v) /
        Complex.sinh (StringsIX.Segment.Plane.Origin.endpoint (M+1) (Line.anisotropy (π*α)) v) / 2 := by
    have h2 := edge_logDeriv (π*α) (Ang.phD α j) (dimR α j) (dimR α j * ((π*α : ℝ) * Complex.I)) ζ
    rw [e1, coth_int] at h2
    exact h2
  have a0 : logDeriv (Inv.edge0 Complex.sinh (π*α) (Ang.phD α j) (dimR α j)) ζ = Complex.cosh v / Complex.sinh v / 2 := by
    have h2 := edge_logDeriv (π*α) (Ang.phD α j) (dimR α j) 0 ζ
    simp only [add_zero] at h2
    rw [e0, coth_int] at h2
    exact h2
  have e2 : (4 * ((M+1+1 : ℕ) : ℂ)) = 2 * (2 * ((M+2 : ℕ) : ℂ)) := by push_cast; ring
  rw [show dimR α j - 2 = M by omega, dMean_origin_trace _ hi hζ, ← hv,
    StringsIX.Segment.Plane.Origin.insertion_eq _ _ _ (General.scalar_ne hre (M+1) (π*α)), a1, a0, hM, e2]
  generalize (2 * ((M+2 : ℕ) : ℂ)) = r
  ring

/-- 09_segments.tex:117-121: I_D = c_D'(H_D - H_0) at b = z = 0. -/
theorem ID_origin {x y : ℝ} (hx : x ≠ 0) (hy : |y| < π * (row α j).c) :
    Inv.ID (Inv.edge0 Complex.sinh (π*α) (Ang.phD α j) (dimR α j)) (Inv.edgeD Complex.sinh (π*α) (Ang.phD α j) (dimR α j))
      (dMean (dimR α j - 2) (π*α) (parityD α j) 0 0) (x + y * Complex.I) =
    Seg.cD (dimR α j) * (Real.log ‖Inv.edgeD Complex.sinh (π*α) (Ang.phD α j) (dimR α j) (x + y * Complex.I)‖ -
      Real.log ‖Inv.edge0 Complex.sinh (π*α) (Ang.phD α j) (dimR α j) (x + y * Complex.I)‖) := by
  have hL := isLen_len h0 h1
  have hb : 0 < π * (row α j).c := (abs_nonneg y).trans_lt hy
  obtain ⟨k, hk⟩ := Ang.phD_int α j
  have G := Inv.geo_plane (π*α) k (r := fun i : Fin 0 => i.elim0) ⟨1, fun i => i.elim0⟩
  rw [← hk] at G
  obtain ⟨g1, g2, g3, g4, g5⟩ := Inv.edges_row (D := dimR α j) Complex.differentiable_sinh G
    (fun ζ hζ => Inv.sinh_row hL hj hj2 hζ)
  have hd0 : ∀ x : ℝ, x ∉ ({0} : Set ℝ) → (dMean (dimR α j - 2) (π*α) (parityD α j) 0 0 x).re = 0 := fun x hx => by
    rw [Steps.imag_plane h0 h1 0 0 hj hj2 hx, Complex.re_mul_ofReal, Complex.I_re, zero_mul]
  obtain ⟨-, v2, v3⟩ := Inv.vertI_spec hb isClosed_singleton (Steps.dMean_hol h0 h1 0 0 hj hj2) hd0
  have hD : 0 < dimR α j := Nat.add_pos_left (u_pos α j hj) _
  have k1 : ∀ v ∈ Ioo (-(π * (row α j).c)) (π * (row α j).c), HasDerivAt (fun y : ℝ =>
      Inv.vertI (dMean (dimR α j - 2) (π*α) (parityD α j) 0 0) (x + y * Complex.I) + 1 / (2 * (dimR α j : ℝ)) *
        (Real.log ‖Inv.edgeD Complex.sinh (π*α) (Ang.phD α j) (dimR α j) (x + y * Complex.I)‖ -
          Real.log ‖Inv.edge0 Complex.sinh (π*α) (Ang.phD α j) (dimR α j) (x + y * Complex.I)‖)) 0 v := fun v hv => by
    have e1 : ((x:ℂ) + v * Complex.I).re = x := by simp
    have e2 : ((x:ℂ) + v * Complex.I).im = v := by simp
    have hS : |((x:ℂ) + v * Complex.I).im| < π * (row α j).c := by rw [e2]; exact abs_lt.2 hv
    have a1 := v3 ((x:ℂ) + v * Complex.I) ⟨hS, by rw [e1]; exact hx⟩
    rw [e1, e2] at a1
    have a2 := Inv.log_vertical (x := x) (y := v) g2.differentiableAt (g4 ((x:ℂ) + v * Complex.I) hS)
    have a3 := Inv.log_vertical (x := x) (y := v) g1.differentiableAt (g3 ((x:ℂ) + v * Complex.I) hS)
    refine (a1.add ((a2.sub a3).const_mul (1 / (2 * (dimR α j : ℝ))))).congr_deriv ?_
    have e3 : ((x:ℂ) + v * Complex.I).re ≠ 0 := by rw [e1]; exact hx
    have e4 : (2 * (dimR α j : ℂ)) = ((2 * (dimR α j : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [dMean_origin h0 h1 hj hj2 e3, e4, Complex.div_ofReal_im, Complex.sub_im]
    ring
  have k2 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun v hv => (k1 v hv).differentiableAt.differentiableWithinAt) (fun v hv => (k1 v hv).deriv)
    (abs_lt.1 hy : y ∈ Ioo (-(π * (row α j).c)) (π * (row α j).c)) (⟨by linarith, hb⟩ : (0:ℝ) ∈ Ioo _ _)
  beta_reduce at k2
  rw [Complex.ofReal_zero, zero_mul, add_zero, v2, g5 (x:ℂ), Complex.conj_ofReal, sub_self, mul_zero, add_zero] at k2
  unfold Inv.ID
  rw [Seg.cD_eq hD]
  linear_combination k2

end Origin

end XXZ.AnnalsGibbs.TBA.Original.Sel
end
