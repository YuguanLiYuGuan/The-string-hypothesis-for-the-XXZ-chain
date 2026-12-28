import StringsIX.SwActual
import StringsIX.CenterMean
import StringsIX.BoundaryNode

/-! Make the estimate at the freely tilted field chosen by the
conditioning argument. The centering constant can vary with the field. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1700000
variable {n d : ℕ}

open Filter WithLp Inversion Inversion.Reorder
open scoped Topology MatrixOrder ComplexOrder InnerProductSpace
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.MetricForm.Line
open PassNorm ScalarQuotient
open XXZ.StringsIX


variable {coupling Δ gL gR z ν : ℝ} {φ : ℕ → ℝ} {periodic : Bool}
  {I : ℕ → Type} [∀ L, Fintype (I L)] [∀ L, Nonempty (I L)]
  {energy : ∀ L, I L → ℝ} {m : ℕ → ℕ}
  {eigen : ∀ L, SectorBasis (I L) L (m L)}


theorem moving_return (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure coupling Δ) (ν-1/2) z)
    (he : ∀ᶠ L in atTop, ∀ i,
      reduced Δ gL gR (φ L) periodic L *ᵥ ofLp (liftVector (eigen L i)) =
        ((energy L i:ℝ):ℂ) • ofLp (liftVector (eigen L i)))
    (F : ∀ L, I L → ℂ) (d : ℕ) (μ : ℂ)
    (hv : ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 z) →
      ∃ (A : Product.State) (y : ℕ → ℂ) (K : ℝ), Tendsto y atTop (𝓝 μ) ∧
        (∀ᶠ L : ℕ in atTop,
          weighted (root (freeExponent coupling (s L) Δ) L) (A L) ≤ K*(L*(1+Real.log L)^d)) ∧
        ∀ᶠ L in atTop, ∀ i, ‖F L i - (L:ℂ)*y L‖ ≤ ‖op (A L) (liftVector (eigen L i))‖) :
    Prob.Negligible (Boundary.thermal coupling energy) (fun L i => F L i - (L:ℂ)*μ) := by
  obtain ⟨s,hs,C,δ,ρ,hC,hδ,hρ,hρ',h⟩ := efficient_domination hν hν' ht hz he
  obtain ⟨A,y,K,hy,hv,he'⟩ := hv s hs
  have ha : Prob.Negligible (Boundary.thermal coupling energy)
      (fun L i => F L i - (L:ℂ)*y L) := by
    refine Prob.Negligible.of_majorant
      (q:=fun L i => ‖op (A L) (liftVector (eigen L i))‖) ?_ he'
    change Tendsto (fun L : ℕ => (∑ i, boltzmann (fun k => -coupling*energy L k) i *
        ‖op (A L) (liftVector (eigen L i))‖)/(L:ℝ)) atTop (𝓝 0)
    refine scaled_price (x:=fun L => ∑ i, boltzmann (fun k => -coupling*energy L k) i *
          ‖op (A L) (liftVector (eigen L i))‖)
          (d:=d) (j:=1) (C:=C*K) hρ hρ' hδ
          (fun _ => sum_nonneg fun _ _ => mul_nonneg (boltzmann_nonneg _ _) (norm_nonneg _)) ?_
    filter_upwards [h,hv] with L hL hV
    obtain ⟨q,hq,hl,hm⟩ := hL
    refine ⟨q,hl,?_⟩
    have hc := single_trace (A:=A L) (boltzmann_nonneg _) (sum_boltzmann _) hq.le hm
    rw [pow_one,mul_assoc C]
    exact hc.trans (mul_le_mul_of_nonneg_left hV hC.le)
  refine (ha.add (.shift _ hy)).congr ?_
  exact Eventually.of_forall fun L i => by ring

#print axioms moving_return
end XXZ.AnnalsGibbs.Gibbs.Bond
end
