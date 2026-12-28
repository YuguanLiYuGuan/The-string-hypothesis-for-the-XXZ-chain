import Bridge.StepsLocalMean
import CutActual
import LocalCLT

/-! thermal/03_gibbs.tex:164–177. The finite-dimensional argument
adapts the project's S8 Bridge.StepsLocalMean (bae0de2f, mean_vector and
cauchy_schwarz). Here the lower bound for the actual sector probability
comes directly from Fourier inversion at the moving saddle. -/
noncomputable section
open Matrix Finset Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace
namespace XXZ.AnnalsGibbs.Original
open TBA TBA.Bridge.Steps
open Step61.Site.Fusion.Spin.Pass Product Gibbs Gibbs.Bond Gibbs.Centered StringsIX.SlopeIX
open Inversion.Reorder (op density single_trace norm_op)
open StringsIX.Resonance.Model (rootAt)
open StringsIX.Resonance.Opp (Both)


set_option maxHeartbeats 1200000

/-- Keep the sector probability as a variable. Its lower bound is only
used after the finite-chain inequality for the projected density. -/
theorem weighted_sector_vector {L M : ℕ} (hL : 0 < L)
    {I : Type} [Fintype I] [Nonempty I] {b z Δ gL gR φ B c : ℝ} {periodic : Bool}
    (hbd : bound b z Δ gL gR ≤ B)
    (hc : 0 < c) (hm : c / Real.sqrt L ≤ mass M (exponent b z Δ gL gR φ periodic L))
    (e : SectorBasis I L M) (E : I → ℝ) (he : Eigen Δ gL gR φ periodic e E) (A : Physical L) :
    ∑ i, boltzmann (fun i => -b * E i) i * ‖op A (liftVector (e i))‖ ≤
      Real.sqrt (((Real.exp (uniformCost B / 2))^2)^2 / c) * (L:ℝ)^(1/4 : ℝ) *
        freeNorm (rootAt b z Δ) A := by
  let P := ((Real.exp (uniformCost B / 2))^2)^2
  have hk := exponent_self b z Δ gL gR φ periodic L
  have hf := free_self b z Δ L
  have h2 := relative_bound (half_sq hk) (half_sq hf) (partition_pos hk) (partition_pos hf)
    (relative_single (boundary_local b z Δ gL gR φ periodic L hbd))
  have h3 := conditional hk (basis_projection e)
    (fun i => sector_gibbs_action b z Δ gL gR φ periodic e i (E i) (he i)) (lift_unit e)
  rw [boltzmann_shift] at h3
  have h4 : ((P:ℂ) • (rootAt b z Δ L * (rootAt b z Δ L)ᴴ) - (mass M (exponent b z Δ gL gR φ periodic L) : ℂ) •
      density (boltzmann fun i => -b * E i) fun i => liftVector (e i)).PosSemidef := by
    rw [rootAt, root_eq _ hf]
    have h5 := h2.1
    exact Matrix.le_iff.mp (h3.trans h5)
  have hq := mass_nonneg hk M
  have h5 := single_trace (A := A) (boltzmann_nonneg _) (sum_boltzmann _) hq h4
  generalize hS : ∑ i, boltzmann (fun i => -b * E i) i * ‖op A (liftVector (e i))‖ = S at h5 ⊢
  have hS0 : 0 ≤ S := hS ▸ sum_nonneg fun i _ => mul_nonneg (boltzmann_nonneg _ i) (norm_nonneg _)
  have hL' : (0:ℝ) < L := Nat.cast_pos.2 (by omega)
  have hsq : 0 < Real.sqrt L := Real.sqrt_pos.2 hL'
  have h7 : S^2 ≤ P/c * Real.sqrt L * Product.weighted (rootAt b z Δ L) A := by
    have h8 := (mul_le_mul_of_nonneg_right hm (sq_nonneg S)).trans h5
    calc S^2 = Real.sqrt L / c * (c / Real.sqrt L * S^2) := by field_simp
      _ ≤ Real.sqrt L / c * (P * Product.weighted (rootAt b z Δ L) A) :=
        mul_le_mul_of_nonneg_left h8 (by positivity)
      _ = _ := by ring
  have hp : 0 < P := by unfold P; positivity
  have h9 := Real.sqrt_le_sqrt h7
  rw [Real.sqrt_sq hS0, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at h9
  have h10 : Real.sqrt (Real.sqrt L) = (L:ℝ)^(1/4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hL'.le]; norm_num
  rw [h10] at h9
  exact h9

theorem gibbs_conditional_cs (b Δ gL gR φ : ℝ) (periodic : Bool)
    {M : ℕ → ℕ} {ν : ℝ} (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hM : Tendsto (fun n : ℕ => (M n : ℝ) / n) atTop (𝓝 ν)) :
    ∃ (z : ℝ) (Z : ℕ → ℝ) (C : ℝ), z ≤ 0 ∧
      HasDerivAt (pressure b Δ) (ν - 1/2) z ∧ Tendsto Z atTop (𝓝 z) ∧ 0 < C ∧
      ∀ᶠ L : ℕ in atTop, HasDerivAt (pressure b Δ) ((M L : ℝ) / L - 1/2) (Z L) ∧
      ∀ {I : Type} [Fintype I] [Nonempty I] (e : SectorBasis I L (M L)) (E : I → ℝ),
        Eigen Δ gL gR φ periodic e E → ∀ A B : Physical L,
        ∑ i, boltzmann (fun i => -b * E i) i *
          ‖⟪liftVector (e i), op (A*B) (liftVector (e i))⟫_ℂ‖ ≤
          C * (L:ℝ)^(1/4 : ℝ) *
            min (freeNorm (rootAt b (Z L) Δ) Aᴴ * ‖B‖) (‖A‖ * freeNorm (rootAt b (Z L) Δ) B) := by
  obtain ⟨z,Z,hz,hd,_,hZ,hdZ,_,_,c,_,hc,_,hbound⟩ :=
    gibbs_local_clt b Δ gL gR φ periodic hν hν' hM
  obtain ⟨P,hP⟩ := cut_bound_near b z Δ gL gR
  let C := Real.sqrt (((Real.exp (uniformCost P / 2))^2)^2 / c)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨z,Z,C,hz,hd,hZ,hC,?_⟩
  filter_upwards [hZ.eventually hP, hdZ,hbound,eventually_gt_atTop (0:ℕ)] with L hp' hs hm hL
  refine ⟨hs,?_⟩
  intro I _ _ e E he A B
  have h1 := weighted_sector_vector hL hp' hc hm.1 e E he
  have hp := boltzmann_nonneg fun i => -b * E i
  have hu := lift_unit e
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · calc _ ≤ ∑ i, boltzmann (fun i => -b * E i) i * ‖op Aᴴ (liftVector (e i))‖ * ‖B‖ := sum_le_sum fun i _ => by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left ((inner_op _ A B).trans
            (mul_le_mul_of_nonneg_left (op_le B (hu i)) (norm_nonneg _))) (hp i)
      _ ≤ _ := by
        rw [← Finset.sum_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (h1 Aᴴ) (norm_nonneg _)
  · calc _ ≤ ∑ i, ‖A‖ * (boltzmann (fun i => -b * E i) i * ‖op B (liftVector (e i))‖) := sum_le_sum fun i _ => by
          rw [mul_left_comm]
          refine mul_le_mul_of_nonneg_left ((inner_op _ A B).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))) (hp i)
          exact (op_le Aᴴ (hu i)).trans (Matrix.l2_opNorm_conjTranspose A).le
      _ ≤ _ := by
        rw [← Finset.mul_sum, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (h1 B) (norm_nonneg _)


#print axioms weighted_sector_vector
#print axioms gibbs_conditional_cs
end XXZ.AnnalsGibbs.Original
end
