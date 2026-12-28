import FnCountCut
import AnnalsGibbs.BondOrder

/-! Use the summed commutator series for the full perturbation H-K.
Gibbs.forward and Gibbs.backward give the two differential equations.
Gibbs.half_comparison applies Grönwall's inequality to them. This
yields both operator comparisons at the same cut in one step. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Growth
open Finset Gibbs Product
open scoped Matrix.Norms.L2Operator Classical
set_option maxHeartbeats 950000
variable {N : ℕ} {a s : Finset ℤ} {T : ℤ → Physical N} {V : Physical N}

open Gibbs.Bond
open scoped MatrixOrder ComplexOrder Topology
open Filter hiding join
variable (b z Δ gL gR φ : ℝ) (periodic : Bool) (L c : ℕ)

def cost (b z Δ gL gR : ℝ) :=
  total 4 8 (size b z Δ) (size b z Δ + bound b z Δ gL gR)

theorem unit_interval {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) (2:ℝ)⁻¹) :
    2 * size b z Δ * |u| ≤ size b z Δ := by
  rw [abs_of_nonneg hu.1]
  nlinarith [mul_le_mul_of_nonneg_left hu.2 (size_nonneg b z Δ)]

theorem perturb_nonneg : 0 ≤ size b z Δ + bound b z Δ gL gR := by
  have hs := size_nonneg b z Δ
  linarith [le_bound b z Δ gL gR]

theorem interaction_le {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) (2:ℝ)⁻¹) :
    ‖interaction (cutExponent b z Δ L c) (exponent b z Δ gL gR φ periodic L) u‖ ≤
      cost b z Δ gL gR := by
  refine (xxz L b z Δ gL gR φ periodic c u 0).2.2.1.trans ?_
  have hj := size_nonneg b z Δ
  have hy := perturb_nonneg b z Δ gL gR
  have hx := unit_interval b z Δ hu
  unfold cost total
  gcongr

theorem radius_le {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) (2:ℝ)⁻¹) (R : ℕ) :
    let K := cutExponent b z Δ L c
    let H := exponent b z Δ gL gR φ periodic L
    let K' := cutAt (indices L) (touching (sites L c)) (term b z Δ L c) R
    ‖interaction K H u - conjugate K' (H-K) u‖ ≤
      2 * remainderBound 4 8 (size b z Δ) (size b z Δ + bound b z Δ gL gR) R := by
  intro K H K'
  refine (xxz L b z Δ gL gR φ periodic c u R).2.2.2.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hj := size_nonneg b z Δ
  have hp := perturb_nonneg b z Δ gL gR
  have hy := perturbation_norm L b z Δ gL gR φ periodic c
  have hx := unit_interval b z Δ hu
  apply Summable.tsum_le_tsum _ ((summable_nat_add_iff R).mpr (sum_extensions _ _ _ _).summable)
    ((summable_nat_add_iff R).mpr (sum_extensions _ _ _ _).summable)
  intro l
  unfold row
  gcongr

theorem radius_tendsto :
    Tendsto (fun R => 2 * remainderBound 4 8 (size b z Δ)
      (size b z Δ + bound b z Δ gL gR) R) atTop (𝓝 0) := by
  simpa only [mul_zero] using
    (remainder_zero 4 8 (size b z Δ) (size b z Δ + bound b z Δ gL gR)).const_mul 2

variable (o : Bool) (n d : ℕ)

theorem relative :
    Relative (half (exponent b z Δ gL gR φ periodic (n+d)))
      (half (splitExponent o (freeExponent b z Δ n) (freeExponent b z Δ d)))
      (Real.exp (cost b z Δ gL gR / 2)) := by
  rw [split_eq]
  have h := half_comparison (cutExponent b z Δ (n+d) (cutSite o n d))
    (exponent b z Δ gL gR φ periodic (n+d))
    (fun _ hu => interaction_le b z Δ gL gR φ periodic _ _ (Set.Ico_subset_Icc_self hu))
  exact relative_boundary _ _ h.1 h.2

theorem both_orders :
    let H := exponent b z Δ gL gR φ periodic (n+d)
    let K := freeExponent b z Δ n
    let T := freeExponent b z Δ d
    let X := NormedSpace.exp H
    let Y := join o (NormedSpace.exp K) (NormedSpace.exp T)
    let P := state H
    let Q := join o (state K) (state T)
    let C := (Real.exp (cost b z Δ gL gR / 2))^2
    X ≤ (C:ℂ) • Y ∧ Y ≤ (C:ℂ) • X ∧
      P ≤ ((C^2:ℝ):ℂ) • Q ∧ Q ≤ ((C^2:ℝ):ℂ) • P := by
  have hh := exponent_self b z Δ gL gR φ periodic (n+d)
  have hk := split_self b z Δ o n d
  have h := relative b z Δ gL gR φ periodic o n d
  have hp := relative_bound (half_sq hh) (half_sq hk) (partition_pos hh) (partition_pos hk) h
  rw [exp_split,join_normalized _ _ _ (free_self b z Δ n).exp_nonneg] at hp
  obtain ⟨F,G,hf,hg,hF,hG⟩ := h
  have hx := And.intro (factor_bound hf hF) (factor_bound hg hG)
  rw [half_sq hh,half_sq hk,exp_split] at hx
  exact ⟨hx.1,hx.2,hp⟩

#print axioms interaction_le
#print axioms radius_le
#print axioms radius_tendsto
#print axioms relative
#print axioms both_orders
end XXZ.AnnalsGibbs.Original.Growth
end
