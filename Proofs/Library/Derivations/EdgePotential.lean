import AFOEdgeDeriv
import AnnalsGibbs.ClaudeTBAAna

/-! Write the primitive defining I as a difference of Fourier integrals.
Compare Smooth.fext_pair in ClaudeTBACauchyPl.lean. -/
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped Topology Real ContDiff
namespace XXZ.AnnalsGibbs.TBA.Smooth.Edge
open Plane


variable {Φ : ℝ → ℂ} {b : ℝ}

theorem waveInt_pair (κ x y : ℝ) :
    waveInt κ (x + y * I) - waveInt κ (x - y * I) =
      2 * (shc y κ : ℂ) * cexp (-(κ * x * I)) := by
  by_cases hk : κ = 0
  · subst κ
    simp only [waveInt, shc, ite_true, ofReal_zero, zero_mul, neg_zero, exp_zero, mul_one]
    linear_combination -2 * (y:ℂ) * I_sq
  have e1 : cexp (-(κ * (x + y * I) * I)) = cexp (-(κ * x * I)) * cexp (y * κ) := by
    rw [← Complex.exp_add]; congr 1; linear_combination -(κ:ℂ) * y * I_sq
  have e2 : cexp (-(κ * (x - y * I) * I)) = cexp (-(κ * x * I)) * cexp (-(y * κ)) := by
    rw [← Complex.exp_add]; congr 1; linear_combination (κ:ℂ) * y * I_sq
  simp only [waveInt, shc, ite_eq_right hk, e1, e2, ofReal_div, ofReal_sinh, ofReal_mul, Complex.sinh]
  ring

theorem prim_pair (h : Decay b Φ) {y : ℝ} (hy : |y| ≤ b) (x : ℝ) :
    mulS Φ y x = (π / 2 : ℂ) * (prim Φ (x + y * I) - prim Φ (x - y * I)) := by
  have i₁ := prim_int h (w := x + y * I) (by simpa using hy)
  have i₂ := prim_int h (w := x - y * I) (by simpa using hy)
  unfold mulS prim
  rw [← mul_sub, ← integral_sub i₁ i₂, mul_left_comm, ← integral_const_mul (π / 2 : ℂ)
    (fun κ : ℝ => Φ κ * waveInt κ (x + y * I) - Φ κ * waveInt κ (x - y * I))]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun κ => ?_)
  dsimp only
  rw [← mul_sub, waveInt_pair, ofReal_mul]
  ring

theorem potential_smooth (hb : 0 < b) (h : ∀ n, Decay b (weighted Φ n)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Ang.Jf Φ p.1 p.2) {p | |p.2| ≤ b} := by
  have h0 : Decay b Φ := by
    simpa only [show weighted Φ 0 = Φ from funext fun κ => by simp [weighted]] using h 0
  have hs := prim_smooth hb h
  have hx : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1 : ℂ)) := ofRealCLM.contDiff.comp contDiff_fst
  have hy : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.2 : ℂ) * I) :=
    (ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const
  have hp : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => prim Φ (p.1 + p.2 * I)) {p | |p.2| ≤ b} :=
    hs.comp (f := fun p : ℝ × ℝ => p.1 + p.2 * I) (hx.add hy).contDiffOn (fun p h => by simpa using h)
  have hm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => prim Φ (p.1 - p.2 * I)) {p | |p.2| ≤ b} :=
    hs.comp (f := fun p : ℝ × ℝ => p.1 - p.2 * I) (hx.sub hy).contDiffOn (fun p h => by simpa using h)
  refine reCLM.contDiff.comp_contDiffOn ?_ (f := fun p : ℝ × ℝ => mulS Φ p.2 p.1)
  refine (contDiffOn_const (c := (π / 2 : ℂ)) |>.mul (hp.sub hm)).congr ?_
  exact fun p h => prim_pair h0 h p.1

#print axioms waveInt_pair
#print axioms prim_pair
#print axioms potential_smooth
end XXZ.AnnalsGibbs.TBA.Smooth.Edge
end
