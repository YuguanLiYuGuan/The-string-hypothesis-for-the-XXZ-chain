import AFOColumn
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! 05_column.tex, Proposition 3.9, Step 4(II), lines 168–182.
The temperature variables are still independent on the spin side. -/

noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Division
open Finset Gibbs Gibbs.Bond Gibbs.Centered Filter
open Distinct.ColumnTrace Distinct.ColumnTrace.Charge.Grid
open scoped Matrix.Norms.L2Operator Topology Real
variable {L m : ℕ} {W : Q.Weights} {z Δ : ℝ} {u : ℂ}

/-- Mixed temperature coefficient of the ratio of physical spin traces.
The factor 1/L comes from differentiating the logarithm per site. -/
def ratioCoeff (W : Q.Weights) (z Δ : ℝ) (k : ℕ) (P A : Product.Physical L) : ℂ :=
  (1 / (L : ℂ)) * Jets.mixed direction univ
    (fun β : Variables k => spin W z Δ A β / spin W z Δ P β) 0

def insertionCoeff (W : Q.Weights) (m : ℕ) (u : ℂ) (z Δ : ℝ) (k L : ℕ) : ℂ :=
  ratioCoeff W z Δ k (Steps.passP W m L u 0) (deriv (Steps.passP W m L u) 0)

theorem observable_analytic (z Δ : ℝ) (X : Product.Physical L) :
    AnalyticAt ℂ (observable z Δ X) 0 := by
  have hd (Y : Product.Physical L) :=
    (amp_diff (freeExponent 0 z Δ L) (gen Δ L) Y).analyticAt 0
  refine (hd X).div (hd 1) ?_
  rw [amp, zero_smul, NormedSpace.exp_zero, one_mul, mean, mul_one,
    mean_one (free_self 0 z Δ L)]
  exact one_ne_zero

/-- Replacing the denominator by the trace with the identity insertion
gives the normalized k-th derivative, including k = 0. -/
theorem replacement_eq (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (hL : 2 ≤ L) (k : ℕ) (X : Product.Physical L) :
    ratioCoeff W z Δ k 1 X =
      (1 / (L : ℂ)) * iteratedDeriv k (observable z Δ X) 0 := by
  have hs := spin_same (z:=z) (k:=k) hW hw hΔ hL
  have hh := (hs X).ratio (hs 1) (by
    rw [spin_zero hW hw hΔ hL, mean, mul_one, mean_one (free_self 0 z Δ L)]
    exact one_ne_zero)
  unfold ratioCoeff
  rw [hh.equal univ]
  change (1 / (L : ℂ)) * Jets.mixed direction univ
    (fun β : Variables k => observable z Δ X (∑ i, β i)) 0 = _
  rw [sum_jet (observable_analytic z Δ X), card_univ, Fintype.card_fin]

/-- Analyticity of the error and of the second ratio suffices for additivity. -/
theorem ratioCoeff_sub (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (hL : 2 ≤ L) (k : ℕ) (P A : Product.Physical L)
    (hd : AnalyticAt ℂ (difference W z Δ P A) (0 : Variables k)) :
    ratioCoeff W z Δ k P A - ratioCoeff W z Δ k 1 A =
      (1 / (L : ℂ)) * Jets.mixed direction univ (difference W z Δ P A) (0 : Variables k) := by
  have hs := spin_same (z:=z) (k:=k) hW hw hΔ hL
  have hh := (hs A).ratio (hs 1) (by
    rw [spin_zero hW hw hΔ hL,mean,mul_one,mean_one (free_self 0 z Δ L)]
    exact one_ne_zero)
  have he : difference W z Δ P A +
      (fun β : Variables k => spin W z Δ A β / spin W z Δ (L:=L) 1 β) =
      (fun β => spin W z Δ A β / spin W z Δ P β) := by
    funext β
    exact sub_add_cancel _ _
  have ht := Jets.add direction hd hh.left univ
  rw [he] at ht
  unfold ratioCoeff
  rw [ht, mul_add, add_sub_cancel_right]

theorem replacement_bound (hc : Coefficient W m u z Δ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop,
      ‖(1 / (L : ℂ)) * Jets.mixed direction univ (difference W z Δ (Steps.passP W m L u 0)
        (deriv (Steps.passP W m L u) 0)) (0 : Variables k)‖ ≤
          C * L^k * Real.exp (-γ*L) := by
  obtain ⟨γ,hγ,h⟩ := hc
  refine ⟨γ,hγ,fun k => ?_⟩
  obtain ⟨C,hC,hk⟩ := h k
  refine ⟨C,hC,?_⟩
  filter_upwards [hk,eventually_ge_atTop 1] with L hL h1
  have hp : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  rw [norm_mul,norm_div,norm_one,Complex.norm_natCast,one_div,inv_mul_le_iff₀ hp]
  exact hL.2.2.2.trans_eq (by rw [pow_succ]; ring)

theorem replacement_error (hc : Coefficient W m u z Δ) (k : ℕ) :
    Tendsto (fun L : ℕ => (1 / (L : ℂ)) * Jets.mixed direction univ
      (difference W z Δ (Steps.passP W m L u 0) (deriv (Steps.passP W m L u) 0))
      (0 : Variables k)) atTop (𝓝 0) := by
  obtain ⟨γ,hγ,h⟩ := replacement_bound hc
  obtain ⟨C,_,hk⟩ := h k
  have ht : Tendsto (fun L : ℕ => C * (L : ℝ)^k * Real.exp (-γ*L)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast, ← mul_assoc, mul_zero] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) γ hγ).comp
        tendsto_natCast_atTop_atTop).const_mul C
  exact squeeze_zero_norm' hk ht

#print axioms observable_analytic
#print axioms replacement_eq
#print axioms ratioCoeff_sub
#print axioms replacement_bound
#print axioms replacement_error
end XXZ.AnnalsGibbs.TBA.Bridge.Division
end
