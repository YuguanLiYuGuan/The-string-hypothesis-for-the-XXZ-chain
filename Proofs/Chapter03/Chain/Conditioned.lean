import Bridge.StepsLocalSector
import LocalCLT
import ConditionalRatio
import CutActual

/-! Both inequalities of thermal/03_gibbs.tex:110–125.
Use Steps.piece_le (fixed S8, Bridge/StepsLocalSector.lean),
the exact finite-dimensional compression and trace over the complementary subsystem estimate.
Both estimates for sector probabilities now come from Fourier
inversion with the moving field selected for the full chain. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original
open Matrix Filter Gibbs Gibbs.Bond Gibbs.Centered TBA.Bridge
open Step61.Site.Fusion.Spin.Pass
open scoped Topology MatrixOrder ComplexOrder
set_option maxHeartbeats 900000

theorem conditional_piece (b Δ gL gR φ : ℝ) (periodic : Bool)
    {M : ℕ → ℕ} {ν δ : ℝ} (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hM : Tendsto (fun n : ℕ => (M n : ℝ) / n) atTop (𝓝 ν)) (hδ : 0 < δ) :
    ∃ (z : ℝ) (Z : ℕ → ℝ) (C K : ℝ), z ≤ 0 ∧
      HasDerivAt (pressure b Δ) (ν - 1/2) z ∧ Tendsto Z atTop (𝓝 z) ∧ 0 < C ∧ 0 < K ∧
      ∀ᶠ L : ℕ in atTop, HasDerivAt (pressure b Δ) ((M L : ℝ) / L - 1/2) (Z L) ∧
        0 < mass (M L) (exponent b (Z L) Δ gL gR φ periodic L) ∧
        ∀ (o : Bool) (n d : ℕ), n+d = L → δ * L ≤ (d : ℝ) →
          ∀ X : Product.Physical n, 0 ≤ X →
            let H := exponent b (Z L) Δ gL gR φ periodic (n+d)
            let r := (⨆ k, mass k (freeExponent b (Z L) Δ d)) / mass (M L) H
            let w := (mean (freeExponent b (Z L) Δ n) X).re
            (Steps.condState (M L) H * Product.join o X 1).trace.re ≤ C * r * w ∧
              C * r * w ≤ K * w := by
  obtain ⟨z,Z,A,hz,hd,hZ,hA,h⟩ :=
    (gibbs_local_clt b Δ gL gR φ periodic hν hν' hM).conditional_ratio hδ
  obtain ⟨B,hB⟩ := cut_bound_near b z Δ gL gR
  let C := (((Real.exp (uniformCost B / 2))^2)^2)^2
  have hC : 0 < C := by unfold C; positivity
  refine ⟨z,Z,C,C*A,hz,hd,hZ,hC,mul_pos hC hA,?_⟩
  filter_upwards [h,hZ.eventually hB] with L hL hb
  refine ⟨hL.1,hL.2.1,?_⟩
  rintro o n d rfl hlen X hX
  let a := mass (M (n+d)) (exponent b (Z (n+d)) Δ gL gR φ periodic (n+d))
  let f := fun k => mass k (freeExponent b (Z (n+d)) Δ d)
  have ha : 0 < a := hL.2.1
  have hfu : ∀ k, f k ≤ A * a := fun k => (div_le_iff₀ ha).mp (hL.2.2 d hlen k)
  have hf : BddAbove (Set.range f) := ⟨A*a,by rintro _ ⟨k,rfl⟩; exact hfu k⟩
  have hr : (⨆ k, f k) / a ≤ A := (div_le_iff₀ ha).mpr (ciSup_le hfu)
  exact ⟨Steps.piece_le hb φ periodic o n d _ (le_ciSup hf) hX,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hC.le)
      (Clu.mean_pos (free_self _ _ _ _) hX)⟩

end XXZ.AnnalsGibbs.Original
