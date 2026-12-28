import StringsIX.FourthTransfer
import StringsIX.SwTilt
import StringsIX.SwScale
import StringsIX.SwNorm

/-! §5.5. Transfer from the free Gibbs trace to every physical sector
basis diagonalising the chain. The reference field also converges. -/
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


variable {coupling Δ gL gR z ν : ℝ} {φ : ℕ → ℝ} {periodic : Bool}
  {I : ℕ → Type} [∀ L, Fintype (I L)] [∀ L, Nonempty (I L)]
  {energy : ∀ L, I L → ℝ} {m : ℕ → ℕ}
  {eigen : ∀ L, SectorBasis (I L) L (m L)}

theorem efficient_domination (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure coupling Δ) (ν-1/2) z)
    (he : ∀ᶠ L in atTop, ∀ i,
      reduced Δ gL gR (φ L) periodic L *ᵥ ofLp (liftVector (eigen L i)) =
        ((energy L i:ℝ):ℂ) • ofLp (liftVector (eigen L i)))
    : ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 z) ∧ ∃ C δ ρ : ℝ, 0 < C ∧ 0 < δ ∧ 0 ≤ ρ ∧ ρ < 1 ∧
        ∀ᶠ L : ℕ in atTop, ∃ q : ℝ, 0 < q ∧ δ ≤ q * price ρ L ∧
          ((C:ℂ) • (root (freeExponent coupling (s L) Δ) L *
             (root (freeExponent coupling (s L) Δ) L)ᴴ) -
           (q:ℂ) • density (boltzmann (fun i => -coupling*energy L i))
              (fun i => liftVector (eigen L i))).PosSemidef := by
  obtain ⟨Z,s,a,ρ,ha,hρ,hρ',hs,hf⟩ := efficient_tilt hν hν' ht hz
  obtain ⟨C,δ,hC,hδ,h⟩ := domination_of_tilt s (price ρ) (price_pos hρ) ha hf he
  exact ⟨_,hs,C,δ,ρ,hC,hδ,hρ,hρ',h⟩

theorem sum_return (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure coupling Δ) (ν-1/2) z)
    (he : ∀ᶠ L in atTop, ∀ i,
      reduced Δ gL gR (φ L) periodic L *ᵥ ofLp (liftVector (eigen L i)) =
        ((energy L i:ℝ):ℂ) • ofLp (liftVector (eigen L i)))
    (A : Product.State) (d : ℕ)
    (hv : ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 z) → ∃ K : ℝ, ∀ᶠ L : ℕ in atTop,
      weighted (root (freeExponent coupling (s L) Δ) L) (A L) ≤ K*(L*(1+Real.log L)^d)) :
    Tendsto (fun L : ℕ => (∑ i, boltzmann (fun k => -coupling*energy L k) i *
        ‖op (A L) (liftVector (eigen L i))‖)/(L:ℝ)) atTop (𝓝 0) := by
  obtain ⟨s,hs,C,δ,ρ,hC,hδ,hρ,hρ',h⟩ := efficient_domination hν hν' ht hz he
  obtain ⟨K,hv⟩ := hv s hs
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

theorem two_returns (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure coupling Δ) (ν-1/2) z)
    (he : ∀ᶠ L in atTop, ∀ i,
      reduced Δ gL gR (φ L) periodic L *ᵥ ofLp (liftVector (eigen L i)) =
        ((energy L i:ℝ):ℂ) • ofLp (liftVector (eigen L i)))
    (A B : Product.State) (d : ℕ)
    (hv : ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 z) → ∃ K : ℝ, ∀ᶠ L : ℕ in atTop,
      weighted (root (freeExponent coupling (s L) Δ) L) (A L)ᴴ +
      weighted (root (freeExponent coupling (s L) Δ) L) (B L) ≤ K*(1+Real.log L)^d) :
    Tendsto (fun L : ℕ => (∑ i, boltzmann (fun k => -coupling*energy L k) i *
        ‖⟪liftVector (eigen L i),op (A L * B L) (liftVector (eigen L i))⟫_ℂ‖)/(L:ℝ)) atTop (𝓝 0) := by
  obtain ⟨s,hs,C,δ,ρ,hC,hδ,hρ,hρ',h⟩ := efficient_domination hν hν' ht hz he
  obtain ⟨K,hv⟩ := hv s hs
  refine scaled_price (x:=fun L => ∑ i, boltzmann (fun k => -coupling*energy L k) i *
        ‖⟪liftVector (eigen L i),op (A L * B L) (liftVector (eigen L i))⟫_ℂ‖)
        (d:=d) (j:=0) (C:=C*K) hρ hρ' hδ
        (fun _ => sum_nonneg fun _ _ => mul_nonneg (boltzmann_nonneg _ _) (norm_nonneg _)) ?_
  filter_upwards [h,hv] with L hL hV
  obtain ⟨q,hq,hl,hm⟩ := hL
  refine ⟨q,hl,?_⟩
  have hc := paired_trace (A:=A L) (B:=B L) (boltzmann_nonneg _) hq.le hm
  simp only [Nat.zero_add,pow_zero,one_mul,pow_one,mul_assoc C]
  exact hc.trans (mul_le_mul_of_nonneg_left hV hC.le)

#print axioms efficient_domination
#print axioms sum_return
#print axioms two_returns
end XXZ.AnnalsGibbs.Gibbs.Bond
end
