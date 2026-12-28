import StringsIX.ThermoMedian
import StringsIX.FourthCS
import AnnalsGibbs.MedianResult

/-! §5.5. Transfer from the free Gibbs trace to every physical sector
basis diagonalising the chain. The reference field also converges. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1700000
variable {n d : ℕ}

open Filter WithLp Inversion Inversion.Reorder
open scoped Topology MatrixOrder ComplexOrder
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.MetricForm.Line
open PassNorm ScalarQuotient


variable {coupling Δ gL gR z ν : ℝ} {φ : ℕ → ℝ} {periodic : Bool}
  {I : ℕ → Type} [∀ L, Fintype (I L)] [∀ L, Nonempty (I L)]
  {energy : ∀ L, I L → ℝ} {m : ℕ → ℕ}
  {eigen : ∀ L, SectorBasis (I L) L (m L)}

theorem domination_of_tilt {Z a : ℝ} (s : ℕ → Set.Icc (-Z) Z)
    (f : ℕ → ℝ) (hf : ∀ L, 0 < f L) (ha : 0 < a)
    (hpoly : ∀ᶠ L in atTop, a ≤ mass (m L) (freeExponent coupling (s L).val Δ L) * f L)
    (he : ∀ᶠ L in atTop, ∀ i,
      reduced Δ gL gR (φ L) periodic L *ᵥ ofLp (liftVector (eigen L i)) =
        ((energy L i:ℝ):ℂ) • ofLp (liftVector (eigen L i)))
    : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
        ∀ᶠ L : ℕ in atTop, ∃ q : ℝ, 0 < q ∧ δ ≤ q*f L ∧
          ((C:ℂ) • (root (freeExponent coupling (s L).val Δ) L *
             (root (freeExponent coupling (s L).val Δ) L)ᴴ) -
           (q:ℂ) • density (boltzmann (fun i => -coupling*energy L i))
              (fun i => liftVector (eigen L i))).PosSemidef := by
  have hb : Continuous (fun _ : Set.Icc (-Z) Z => coupling) := continuous_const
  have hz : Continuous (fun t : Set.Icc (-Z) Z => t.val) := continuous_subtype_val
  have hΔ : Continuous (fun _ : Set.Icc (-Z) Z => Δ) := continuous_const
  obtain ⟨C,hC⟩ := compact_bound hb hz hΔ (continuous_const (y:=gL)) (continuous_const (y:=gR))
  let H := fun L => freeExponent coupling (s L).val Δ L
  let K := fun L => exponent coupling (s L).val Δ gL gR (φ L) periodic L
  let D := (Real.exp (uniformCost C/2)^2)^2
  have hD : 0 < D := by unfold D; positivity
  have hc (L : ℕ) : state (K L) ≤ (D:ℂ) • state (H L) ∧
      state (H L) ≤ (D:ℂ) • state (K L) := by
    have hl : LocalCut (H L) (K L) C := boundary_local _ _ _ _ _ _ _ _ (hC (s L))
    have hk : IsSelfAdjoint (K L) := exponent_self _ _ _ _ _ _ _ _
    have hh : IsSelfAdjoint (H L) := free_self _ _ _ _
    have hF := half_comparison _ _ hl.bound
    exact relative_bound (half_sq hk) (half_sq hh)
      (partition_pos hk) (partition_pos hh) (relative_boundary _ _ hF.1 hF.2)
  refine ⟨D,a/D,hD,by positivity,?_⟩
  filter_upwards [hpoly,he] with L hqL heL
  have hd : a/D ≤ mass (m L) (K L)*f L := by
    rw [div_le_iff₀ hD,mul_comm _ D,← mul_assoc]
    exact hqL.trans (mul_le_mul_of_nonneg_right (compare_mass _ (hc L).2) (hf L).le)
  refine ⟨mass (m L) (K L),pos_of_mul_pos_left
    ((div_pos ha hD).trans_le hd) (hf L).le,hd,?_⟩
  rw [root_eq _ (free_self _ _ _ _)]
  have hk : IsSelfAdjoint (K L) := exponent_self _ _ _ _ _ _ _ _
  have hyp : ∀ i, K L *ᵥ ofLp (liftVector (eigen L i)) =
      ((-coupling*energy L i + (s L).val*((m L:ℝ)-L/2) : ℝ):ℂ) • ofLp (liftVector (eigen L i)) :=
    fun i => sector_gibbs_action _ _ _ _ _ _ _ (eigen L) i _ (heL i)
  have hcond := conditional hk (basis_projection (eigen L)) hyp (lift_unit (eigen L))
  rw [boltzmann_shift] at hcond
  exact Matrix.le_iff.mp (hcond.trans (hc L).1)


theorem thermo_domination (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure coupling Δ) (ν-1/2) z)
    (he : ∀ᶠ L in atTop, ∀ i,
      reduced Δ gL gR (φ L) periodic L *ᵥ ofLp (liftVector (eigen L i)) =
        ((energy L i:ℝ):ℂ) • ofLp (liftVector (eigen L i)))
    : ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 z) ∧ ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
        ∀ᶠ L : ℕ in atTop, ∃ q : ℝ, 0 < q ∧ δ ≤ q*((L:ℝ)+1) ∧
          ((C:ℂ) • (root (freeExponent coupling (s L) Δ) L *
             (root (freeExponent coupling (s L) Δ) L)ᴴ) -
           (q:ℂ) • density (boltzmann (fun i => -coupling*energy L i))
              (fun i => liftVector (eigen L i))).PosSemidef := by
  obtain ⟨Z,s,a,ha,hs,hpoly⟩ := median_at_density hν hν' ht hz
  exact ⟨_,hs,domination_of_tilt s (fun L => (L:ℝ)+1) (fun L => by positivity) ha hpoly he⟩

#print axioms domination_of_tilt
#print axioms thermo_domination
end XXZ.AnnalsGibbs.Gibbs.Bond
end
