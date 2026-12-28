import ProofDivision

/-! Recover the coefficient of the product of actual temperature rows,
with a fixed (not necessarily commuting) physical insertion on the right. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Division
open Finset Gibbs Gibbs.Bond Gibbs.Centered Filter
open Distinct.ColumnTrace Distinct.ColumnTrace.Charge.Grid
open scoped Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 1100000
variable {L k : ℕ} {W : Q.Weights} {z Δ : ℝ}

def temperature (W : Q.Weights) (L : ℕ) (l : List (Fin k)) (β : Variables k) : Product.Physical L :=
  (l.map (fun i => Steps.passP W 1 L 0 (2 * W.s W.η * β i))).prod

theorem temperature_same (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (hL : 2 ≤ L) (l : List (Fin k)) (x y : Fin L → Bool) :
    Same (fun β => temperature W L l β x y)
      (fun β : Variables k => ((l.map (fun i => evolution (gen Δ L) (β i))).prod) x y) := by
  have h : FirstOrder (basicRow L W) (gen Δ L) := by
    rw [gen, ← Cumulant.generator_eq hW hw hΔ hL]
    exact ordinary_first hW hw (by omega)
  induction l generalizing x with
  | nil => exact Same.scalar _
  | cons i l ih =>
    simp only [temperature, List.map_cons, List.prod_cons, Steps.passP_basic, Matrix.mul_apply]
    refine Same.sum univ (a := fun r β => basicRow L W (β i) x r *
        ((l.map fun j => basicRow L W (β j)).prod) r y)
      (b := fun r β => evolution (gen Δ L) (β i) x r *
        ((l.map fun j => evolution (gen Δ L) (β j)).prod) r y)
      (fun r => Same.times ?_ ?_)
    · refine Same.single (h.analytic _ _) (time_analytic _ _ _) ?_ ?_ i
      · rw [h.zero,at_time_zero]
      · rw [(h.linear _ _).deriv,(time_step _ _ _ 0).deriv,at_time_zero,one_mul]
    · simpa only [temperature,Steps.passP_basic] using ih r

def spin (W : Q.Weights) (z Δ : ℝ) (X : Product.Physical L) (β : Variables k) : ℂ :=
  mean (freeExponent 0 z Δ L) (temperature W L (List.finRange k) β * X)

theorem spin_same (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (hL : 2 ≤ L) (X : Product.Physical L) :
    Same (n:=k) (spin W z Δ X)
      (fun β => amp (freeExponent 0 z Δ L) (gen Δ L) X (∑ i, β i)) := by
  have hs (x y : Fin L → Bool) :
      Same (n:=k) (fun β => temperature W L (List.finRange k) β x y)
        (fun β => evolution (gen Δ L) (∑ i, β i) x y) := by
    simp only [← time_product]
    exact temperature_same hW hw hΔ hL _ _ _
  let ρ := state (freeExponent 0 z Δ L)
  have ht (x y : Fin L → Bool) :
      Same (n:=k) (fun β => (temperature W L (List.finRange k) β * X) x y)
        (fun β => (evolution (gen Δ L) (∑ i, β i) * X) x y) := by
    simp only [Matrix.mul_apply]
    exact Same.sum univ (a:=fun r β => temperature W L (List.finRange k) β x r * X r y)
      (b:=fun r β => evolution (gen Δ L) (∑ i, β i) x r * X r y)
      fun r => (hs x r).times (Same.scalar _)
  have hu (x : Fin L → Bool) :
      Same (n:=k) (fun β => (ρ * (temperature W L (List.finRange k) β * X)) x x)
        (fun β => (ρ * (evolution (gen Δ L) (∑ i, β i) * X)) x x) := by
    simp only [Matrix.mul_apply] at ht ⊢
    exact Same.sum univ (a:=fun r β => ρ x r * ∑ i, temperature W L (List.finRange k) β r i * X i x)
      (b:=fun r β => ρ x r * ∑ i, evolution (gen Δ L) (∑ j, β j) r i * X i x)
      fun r => (Same.scalar _).times (ht r x)
  exact Same.sum univ (a:=fun x β => (ρ * (temperature W L (List.finRange k) β * X)) x x)
    (b:=fun x β => (ρ * (evolution (gen Δ L) (∑ i, β i) * X)) x x) hu

theorem spin_zero (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (hL : 2 ≤ L) (X : Product.Physical L) :
    spin W z Δ X (0 : Variables k) = mean (freeExponent 0 z Δ L) X := by
  have h := (spin_same (z:=z) (k:=k) hW hw hΔ hL X).equal ∅
  simpa only [Jets.empty, Pi.zero_apply, Finset.sum_const_zero, amp,zero_smul,
    NormedSpace.exp_zero,one_mul] using h

end XXZ.AnnalsGibbs.TBA.Bridge.Division
end
