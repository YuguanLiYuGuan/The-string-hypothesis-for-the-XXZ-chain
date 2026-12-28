import ProofBondEmbed

/-! For the open interval 0,...,N-1 the bonds with i+1<N are the same
on both chains. The identity on the remaining sites has expectation one. -/
noncomputable section
namespace XXZ.StringsIX.FiniteDifference.Bonds
open Finset Matrix
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Gibbs Gibbs.Bond XXZ.Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 750000
variable {N R K : ℕ}

theorem rotate_next (i : Fin R) (hi : i.val + 1 < R) :
    (finRotate R i).val = i.val + 1 := by
  cases R with
  | zero => exact Fin.elim0 i
  | succ r =>
    apply coe_finRotate_of_ne_last
    intro h
    rw [h, Fin.val_last] at hi
    omega

theorem left_complex (K : ℕ) (r : ℂ) (A : Product.Physical N) :
    leftPart false N K (r • A) = r • leftPart false N K A := by
  change Product.join false _ (1 : Product.Physical K) = r • Product.join false _ _
  ext x y
  simp only [Product.join, of_apply, Matrix.smul_apply, smul_mul_assoc]

theorem left_unitTerm (K : ℕ) (Δ : ℝ) (i : Fin N) (hi : i.val + 1 < N) :
    leftPart false N K (unitTerm Δ i) = unitTerm Δ (i.castAdd K) := by
  have hr : (i.castAdd K).val + 1 < N+K := by rw [Fin.val_castAdd]; omega
  have hh (j : ℕ) (hj : j < N) (a b : Bool) :
      leftPart false N K (E N j a b) = E (N+K) j a b := by
    simpa [leftStart] using left_E false K hj a b
  unfold unitTerm Grid.Cumulant.term
  rw [rotate_next i hi, rotate_next _ hr, Fin.val_castAdd]
  simp only [Gibbs.Bond.pair, Sz, left_real, left_complex, map_add, map_mul,
    map_sub, map_one, hh _ i.isLt, hh _ hi]

theorem left_H (N K : ℕ) (Δ : ℝ) (w : Fin (N+K) → ℂ) :
    leftPart false N K (H Δ (core N N) (fun i => w (i.castAdd K))) =
      H Δ (core (N+K) N) w := by
  let e : Fin N ↪ Fin (N+K) :=
    ⟨fun i => i.castAdd K, fun _ _ h => Fin.ext (congrArg (fun i : Fin (N+K) => i.val) h)⟩
  have he : (core N N).map e = core (N+K) N := by
    ext i
    simp only [core, mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    intro hi
    exact ⟨⟨i.val, by omega⟩, hi, Fin.ext rfl⟩
  unfold H
  rw [map_sum, ← he, sum_map]
  refine sum_congr rfl fun i hi => ?_
  rw [left_complex, left_unitTerm K Δ i (mem_filter.mp hi).2]
  rfl

theorem add_mean (N K : ℕ) (X : Product.Physical N) (z Δ : ℝ) (w : Fin (N+K) → ℂ) :
    mean z Δ (leftPart false N K X) (core (N+K) N) w =
      mean z Δ X (core N N) (fun i => w (i.castAdd K)) := by
  unfold mean Z evaluate
  rw [← left_H, ← left_exp, ← map_mul, expected_left, expected_left]

theorem embed_mean (h : N ≤ R) (X : Product.Physical N) (z Δ : ℝ) (w : ℂ) :
    mean z Δ (embed h X) (core R N) (fun _ => w) =
      mean z Δ X (core N N) (fun _ => w) := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [embed_add, add_mean]

#print axioms left_unitTerm
#print axioms left_H
#print axioms add_mean
#print axioms embed_mean
end XXZ.StringsIX.FiniteDifference.Bonds
