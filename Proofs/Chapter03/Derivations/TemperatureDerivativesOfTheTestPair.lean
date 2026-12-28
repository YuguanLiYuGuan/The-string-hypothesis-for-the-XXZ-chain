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

open StringsIX.Resonance.Opp.General (dLimit)
variable {ph : Bool}

theorem plane_bulk (ha : Product.PassNorm.Admissible (M+1) ph t (u.im - Line.phase ph))
    (hx : u.re ≠ 0) (z : ℝ) (hi : Product.ScalarQuotient.Interior (M+1) (Line.anisotropy t)) :
    ∃ B K δ : ℝ, Bulk (localF Complex.sinh (M+1) (Line.anisotropy t)
      (AxisPair.par (Q.hyperbolic t) (M+1) u)) (lineF Complex.sinh (M+1) (Line.anisotropy t))
      (dualF Complex.sinh (M+1) (Line.anisotropy t)) 0 z (Real.cos t) B K δ := by
  rw [Steps.point_sinh M t ph u]
  have hl := laws_sinh hi (Product.ScalarQuotient.scalar_ne_point
    (M+1) ph t (u.im - Line.phase ph) hx)
  obtain ⟨_,_,_,h⟩ := Opp.strict_caps 0 z (Real.cos t) ha hx hi
  have h0 := h.self_of_nhds
  obtain ⟨B,K,δ,hc⟩ := capsR_of_decay (z:=z) hl h0.pos
    (fun n i j => by rw [PairAxis.passR_sinh,← Opp.normal_P]; exact h0.norm n i j)
    h0.pos h0.dg
    (h.mono fun w hw n i j => by rw [PairAxis.resR_sinh hi]; exact hw.res n i j)
  exact ⟨B,K,δ,hl,respR_preserves (graded_localF Complex.sinh_zero _),hc⟩

theorem column_easyPlane (ha : Product.PassNorm.Admissible (M+1) ph t (u.im - Line.phase ph))
    (hx : u.re ≠ 0) (hi : Product.ScalarQuotient.Interior (M+1) (Line.anisotropy t))
    (A : PairLine (Q.hyperbolic t) k (M+1) z u) :
    Jets.mixed (shiftDir (Q.hyperbolic t) k) univ (fun l => Complex.log (A.value l)) 0 =
      iteratedDeriv k (fun b : ℝ => dLimit M hi b z u) 0 := by
  obtain ⟨B,K,δ,hb⟩ := plane_bulk ha hx z hi
  have hc : (Q.hyperbolic t).c (Q.hyperbolic t).η = (Real.cos t : ℂ) := by
    change Complex.cosh (Complex.I * (t:ℂ)) = _
    rw [mul_comm,Complex.cosh_mul_I,Complex.ofReal_cos]
  have hw := Steps.eta_sinh_ne (PairCol.interior_of (Steps.eta_sinh t) ha)
  have r := column_II (c:=1) (Physical.sinh t) hw hc (easyPlane ha hx z) hb
    (fun l n => by
      change term (localF Complex.sinh (M+1) (Q.hyperbolic t).η _) l n = _
      rw [Steps.eta_sinh, one_smul]) ((Steps.lead_sinh hx ha z k).2 A)
  simpa only [dLimit, Steps.par_sinh, centreR_sinh hi, one_mul] using r

#print axioms column_easyPlane
end XXZ.AnnalsGibbs.TBA.Bridge.Division
