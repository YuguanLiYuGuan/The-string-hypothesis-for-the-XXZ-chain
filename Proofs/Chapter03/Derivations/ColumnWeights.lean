import AFOMatch
import ProofTraceXXZ
import Bridge.AxisSplitLimit
import Bridge.StepsColLine

/-! Proposition 3.9. Apply the periodic computation to the actual auxiliary pair. -/
set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Division
open Distinct.ColumnTrace (Physical Jets.mixed)
open AxisPair (PairLine shiftDir)
open AxPass AxPass.Periodic Finset
open StringsIX StringsIX.Resonance
open Step61.Site.Fusion.Spin.MetricForm (Line.phase Line.anisotropy Line.point)
variable {u : ℂ} {k M : ℕ} {Δ t z : ℝ}
set_option maxHeartbeats 700000

theorem column_isotropic (hx : u.re ≠ 0) (hy : |u.im| < 1)
    (A : PairLine Q.rational k (M+1) z u) :
    Jets.mixed (shiftDir Q.rational k) univ (fun l => Complex.log (A.value l)) 0 =
      iteratedDeriv k (fun b : ℝ => dRat b z (M+2) u) 0 := by
  obtain ⟨B,K,δ,hb⟩ := rat_bulk M hx hy 0 z 1
  have r := column_II (c:=1) Physical.linear Complex.I_ne_zero (by simp [Q.rational])
    (isotropic M hx hy z) hb (fun l n => by
      simp only [localRow, PairAxis.par_rational, one_smul]
      rfl) ((Steps.lead_isotropic (by omega) hy hx z k).2 A)
  simpa only [dRat_centre, one_mul] using r

theorem term_sine (M : ℕ) (t : ℝ) (u : ℂ) (l n : ℕ) :
    term (localRow (Q.trigonometric t) (M+1) u) l n =
    (-Complex.I) • term (localF Complex.sinh (M+1) (t:ℂ)
      (Product.Sine.pt (M+1) t u.re u.im)) l n := by
  change term (localF Complex.sin (M+1) (Complex.I*t)
    (AxisPair.par (Q.trigonometric t) (M+1) u)) l n = _
  simp only [term, PairAxis.passR_sine, PairAxis.derR_sine, PairAxis.par_sine,
    mul_zero, join_scale, ← Finset.smul_sum]

theorem column_easyAxis (hΔ : 1 < Δ) (hx : Real.sin (u.re/2) ≠ 0)
    (hy : |u.im| < Real.arcosh Δ)
    (A : PairLine (Q.trigonometric (Real.arcosh Δ)) k (M+1) z u) :
    Jets.mixed (shiftDir (Q.trigonometric (Real.arcosh Δ)) k) univ
      (fun l => Complex.log (A.value l)) 0 =
      iteratedDeriv k (fun b : ℝ => dSin hΔ b z (M+2) u) 0 := by
  obtain ⟨B,K,δ,hb⟩ := sine_bulk M hy hx 0 z Δ
  have hp := easyAxis M hx hy z
  rw [Real.cosh_arcosh hΔ.le] at hp
  have hc : (Q.trigonometric (Real.arcosh Δ)).c (Q.trigonometric (Real.arcosh Δ)).η = Δ := by
    change Complex.cos (Complex.I * (Real.arcosh Δ:ℂ)) = _
    rw [mul_comm,Complex.cos_mul_I,← Complex.ofReal_cosh, Real.cosh_arcosh hΔ.le]
  have r := column_II (Physical.sin _) (PairAxis.sine_eta ((abs_nonneg _).trans_lt hy))
    hc hp hb (term_sine M _ u) ((Steps.lead_easyAxis (by omega) hy hx z k).2 A)
  simp only [dSin_centre, iteratedDeriv_const_mul_field]
  exact r

#print axioms column_isotropic
#print axioms column_easyAxis
end XXZ.AnnalsGibbs.TBA.Bridge.Division
