import AFOReplaceLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Differentiate the normalized spin trace with respect to the test-pair
displacement before taking any temperature derivatives. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Division
open Finset Gibbs Gibbs.Bond Gibbs.Centered Filter
open Distinct.ColumnTrace Distinct.ColumnTrace.Charge.Grid
open scoped Matrix.Norms.L2Operator Topology Real
variable {m L k : ℕ} {W : Q.Weights} {z Δ : ℝ} {u : ℂ}

def testLogCoeff (W : Q.Weights) (m : ℕ) (u : ℂ) (z Δ : ℝ) (k L : ℕ) : ℂ :=
  (1 / (L : ℂ)) * Jets.mixed direction univ (fun β : Variables k =>
    deriv (fun t : ℂ => Complex.log (spin W z Δ (Steps.passP W m L u t) β)) 0) 0

theorem spin_hasDerivAt {P : ℂ → Product.Physical L} (hd : DifferentiableAt ℂ P 0)
    (β : Variables k) :
    HasDerivAt (fun t => spin W z Δ (P t) β) (spin W z Δ (deriv P 0) β) 0 := by
  let T := (Matrix.traceLinearMap (Fin L → Bool) ℂ ℂ).toContinuousLinearMap
  have h := (hd.hasDerivAt.const_mul (temperature W L (List.finRange k) β)).const_mul
    (state (freeExponent 0 z Δ L))
  exact T.hasFDerivAt.comp_hasDerivAt (0 : ℂ) h

theorem log_germ (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (hL : 2 ≤ L) {P : ℂ → Product.Physical L} (hd : DifferentiableAt ℂ P 0)
    (hp : ‖mean (freeExponent 0 z Δ L) (P 0) - 1‖ < 1) :
    (fun β : Variables k => deriv (fun t : ℂ => Complex.log (spin W z Δ (P t) β)) 0) =ᶠ[𝓝 0]
      fun β => spin W z Δ (deriv P 0) β / spin W z Δ (P 0) β := by
  have h0 : spin W z Δ (P 0) (0 : Variables k) ∈ Complex.slitPlane := by
    rw [spin_zero hW hw hΔ hL]
    simpa only [add_sub_cancel] using Complex.mem_slitPlane_of_norm_lt_one hp
  have h := (spin_same (z:=z) (k:=k) hW hw hΔ hL (P 0)).left.continuousAt
  filter_upwards [h (Complex.isOpen_slitPlane.mem_nhds h0)] with β hβ
  exact ((spin_hasDerivAt (W:=W) (z:=z) (Δ:=Δ) hd β).clog hβ).deriv

theorem testLogCoeff_eq (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (hp : PhysicalEstimate W m u z Δ) (k : ℕ) :
    testLogCoeff W m u z Δ k =ᶠ[atTop] insertionCoeff W m u z Δ k := by
  obtain ⟨E,δ,_,hδ,hd⟩ := small_denominator hp.2.1
  have lim : Tendsto (fun L : ℕ => E * Real.exp (-δ*L)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      (Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
        (neg_neg_of_pos hδ))).const_mul E
  filter_upwards [eventually_ge_atTop 2,lim.eventually (gt_mem_nhds zero_lt_one)] with L hL he
  have hh := log_germ (k:=k) hW hw hΔ hL (hp.1 L) ((hd L).trans_lt he)
  exact congrArg (fun c : ℂ => (1 / (L : ℂ)) * c)
    (Jets.congr direction hh univ).self_of_nhds

theorem testLogCoeff_tendsto (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (hp : PhysicalEstimate W m u z Δ) (k : ℕ) {r : ℂ}
    (ht : Tendsto (fun L : ℕ => (1 / (L : ℂ)) * iteratedDeriv k
      (observable z Δ (deriv (Steps.passP W m L u) 0)) 0) atTop (𝓝 r)) :
    Tendsto (testLogCoeff W m u z Δ k) atTop (𝓝 r) :=
  (replace_tendsto hW hw hΔ (coefficient hW hw hΔ hp) k ht).congr'
    (testLogCoeff_eq hW hw hΔ hp k).symm

#print axioms spin_hasDerivAt
#print axioms log_germ
#print axioms testLogCoeff_eq
#print axioms testLogCoeff_tendsto
end XXZ.AnnalsGibbs.TBA.Bridge.Division
end
