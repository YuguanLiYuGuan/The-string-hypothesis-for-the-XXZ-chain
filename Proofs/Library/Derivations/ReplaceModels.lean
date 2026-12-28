import AFOReplaceLeading

/-! Instantiate the periodic limit for the three physical weights. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Division
open Finset Gibbs Gibbs.Bond Gibbs.Centered Filter
open Distinct.ColumnTrace Distinct.ColumnTrace.Charge.Grid
open StringsIX StringsIX.QtmClose StringsIX.QtmClose.Expansion
open scoped Matrix.Norms.L2Operator Topology Real
variable {m L k : ℕ} {W : Q.Weights} {z Δ : ℝ} {u : ℂ}

open AxisPair (PairLine shiftDir)
open Step61.Site.Fusion.Spin.MetricForm (Line.phase)

def PeriodicResponse (W : Q.Weights) (m : ℕ) (u : ℂ) (z Δ : ℝ) (k : ℕ) : Prop :=
  Nonempty (PairLine W k m z u) ∧ ∀ A : PairLine W k m z u,
    Tendsto (fun L : ℕ => (1 / (L : ℂ)) * iteratedDeriv k
      (observable z Δ (deriv (Steps.passP W m L u) 0)) 0) atTop
      (𝓝 (Jets.mixed (shiftDir W k) univ (fun l => Complex.log (A.value l)) 0))

theorem periodic_response (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (hp : PhysicalEstimate W m u z Δ)
    (h : Nonempty (PairLine W k m z u) ∧ ∀ A : PairLine W k m z u, Steps.Leading A) :
    PeriodicResponse W m u z Δ k :=
  ⟨h.1,fun A => periodic_limit hW hw hΔ hp (h.2 A)⟩

theorem periodic_isotropic (M : ℕ) (hx : u.re ≠ 0) (hy : |u.im| < 1) (z : ℝ) (k : ℕ) :
    PeriodicResponse Q.rational (M+1) u z 1 k :=
  periodic_response Physical.linear Complex.I_ne_zero (by simp [Q.rational]) (isotropic M hx hy z)
    (Steps.lead_isotropic (by omega) hy hx z k)

theorem periodic_easyAxis (M : ℕ) {t : ℝ} (hx : Real.sin (u.re/2) ≠ 0)
    (hy : |u.im| < t) (z : ℝ) (k : ℕ) :
    PeriodicResponse (Q.trigonometric t) (M+1) u z (Real.cosh t) k := by
  apply periodic_response (Physical.sin t) (PairAxis.sine_eta ((abs_nonneg _).trans_lt hy)) _
    (easyAxis M hx hy z) (Steps.lead_easyAxis (by omega) hy hx z k)
  change Complex.cos (Complex.I * (t:ℂ)) = _
  rw [mul_comm,Complex.cos_mul_I,Complex.ofReal_cosh]

theorem periodic_easyPlane {M : ℕ} {ph : Bool} {t : ℝ}
    (ha : Product.PassNorm.Admissible (M+1) ph t (u.im - Line.phase ph))
    (hx : u.re ≠ 0) (z : ℝ) (k : ℕ) :
    PeriodicResponse (Q.hyperbolic t) (M+1) u z (Real.cos t) k := by
  have hr := PairCol.interior_of (Steps.eta_sinh t) ha
  apply periodic_response (Physical.sinh t) (Steps.eta_sinh_ne hr) _
    (easyPlane ha hx z) (Steps.lead_sinh hx ha z k)
  change Complex.cosh (Complex.I * (t:ℂ)) = _
  rw [mul_comm,Complex.cosh_mul_I,Complex.ofReal_cos]

theorem periodic_rows {α x : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) {j : ℕ} (hj : 1 ≤ j)
    (hj2 : (j:ℕ∞) ≤ Plane.len α) (hx : x ≠ 0) (z : ℝ) (k : ℕ) :
    PeriodicResponse (Q.hyperbolic (π*α)) (Inv.dimR α j - 2 + 1)
      (x + (Line.phase (parityD α j) : ℂ) * Complex.I) z (Real.cos (π*α)) k := by
  have hy : |(0:ℝ)| < π * (Plane.row α j).c := by
    rw [abs_zero]
    exact mul_pos Real.pi_pos ((Plane.isLen_len h0 h1).c_pos hj hj2)
  apply periodic_easyPlane (ph:=parityD α j)
  · simpa using row_admissible h0 h1 hj hj2 hy
  · simpa using hx

#print axioms periodic_response
#print axioms periodic_isotropic
#print axioms periodic_easyAxis
#print axioms periodic_easyPlane
#print axioms periodic_rows
end XXZ.AnnalsGibbs.TBA.Bridge.Division
end
