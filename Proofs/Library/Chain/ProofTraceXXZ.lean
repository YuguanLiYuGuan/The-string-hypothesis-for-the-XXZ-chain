import ProofTrace
import Bridge.AngleCont

/-! The sine normalization in the easy-axis case, and all allowed rows
for rational and irrational angles in the easy-plane case. -/
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.AxPass.Periodic
open AnnalsGibbs
open Matrix Finset Product StringsIX.Resonance StringsIX.Resonance.Model
open Step61.Site.Fusion.Spin.Pass (Bits)
open StringsIX.Resonance.Opp (Both transport)
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Letter → ℂ → Matrix ι ι ℂ}
  {e f : ι → ℂ} {b z Δ B K δ : ℝ}

open Step61.Site.Fusion.Spin.MetricForm (Line.anisotropy Line.point)
open scoped Real

theorem join_scale {m n : ℕ} (A : Physical m) (Y : Physical n) (c : ℂ) :
    join false (c • A) Y = c • join false A Y := by
  ext x y
  simp only [join,Matrix.of_apply,Matrix.smul_apply,smul_mul_assoc]

theorem sine_error (m : ℕ) (t v : ℂ) (l n : ℕ) :
    let H := localF Complex.sin m (Complex.I*t) v
    let G := localF Complex.sinh m t (-Complex.I*v)
    term H l n - retained H (lineF Complex.sin m (Complex.I*t)) (dualF Complex.sin m (Complex.I*t)) l n =
    (-Complex.I) • (term G l n - retained G (lineF Complex.sinh m t) (dualF Complex.sinh m t) l n) := by
  simp only [term,retained,colR,rowR,PairAxis.passR_sine,PairAxis.derR_sine,
    PairAxis.lineF_sine,PairAxis.dualF_sine,mul_zero,smul_comm _ (-Complex.I),
    join_scale,← Finset.smul_sum,smul_sub]

theorem easyAxis_sine (M : ℕ) {t : ℝ} {u : ℂ} (hx : Real.sin (u.re/2) ≠ 0)
    (hy : |u.im| < t) (z : ℝ) :
    Estimate (localF Complex.sin (M+1) (Complex.I*t) (AxisPair.par (Q.trigonometric t) (M+1) u))
      (lineF Complex.sin (M+1) (Complex.I*t)) (dualF Complex.sin (M+1) (Complex.I*t)) z (Real.cosh t) := by
  obtain ⟨C,γ,hC,hγ,h⟩ := easyAxis M hx hy z
  refine ⟨C,γ,hC,hγ,fun l n => ?_⟩
  have he := sine_error (M+1) t (AxisPair.par (Q.trigonometric t) (M+1) u) l n
  dsimp only at he
  rw [PairAxis.par_sine] at he
  rw [he]
  simpa only [one_mul] using (h l n).scale (v := -Complex.I) (J := 1) (by simp)

theorem rows {α x y : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) {k : ℕ} (hk : 1 ≤ k)
    (hk2 : (k:ℕ∞) ≤ Plane.len α) (hx : x ≠ 0) (hy : |y| < π * (Plane.row α k).c) (z : ℝ) :
    let m := Inv.dimR α k - 2 + 1
    let η := Line.anisotropy (π*α)
    let v := Line.point m (parityD α k) (π*α) x y
    Estimate (localF Complex.sinh m η v) (lineF Complex.sinh m η) (dualF Complex.sinh m η) z
      (Real.cos (π*α)) :=
  easyPlane (row_admissible h0 h1 hk hk2 hy) hx z

#print axioms join_scale
#print axioms sine_error
#print axioms easyAxis_sine
#print axioms rows
end XXZ.AnnalsGibbs.TBA.Bridge.AxPass.Periodic
end
