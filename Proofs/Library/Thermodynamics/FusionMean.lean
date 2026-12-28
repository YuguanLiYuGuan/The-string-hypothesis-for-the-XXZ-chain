import XXZ.PhaseFourFusionBlock
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Step 70, §3.2. Averages over the auxiliary spectral angle.
The parameter of the XXZ chain is not averaged. -/
noncomputable section
open Filter MeasureTheory Finset
open scoped Topology Classical
namespace XXZ.Step70.Fusion

variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

/-- Bounded indicators with equal integrals, not assumed independent. -/
theorem average_zero {F : ℕ → ℕ → α → ℝ}
    (hi : ∀ n b, Integrable (F n b) μ)
    (hp : ∀ n b a, F n b a ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ n b, (∫ a, F n b a ∂μ) = ∫ a, F n 0 a ∂μ)
    (hc : ∀ N, ∀ᵐ a ∂μ, ∀ᶠ n in atTop, ∑ b ∈ range N, F n b a ≤ 1) :
    Tendsto (fun n => ∫ a, F n 0 a ∂μ) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun ε hε => Eventually.of_forall (fun n => hε.trans_le
    (integral_nonneg (fun a => (hp _ _ _).1))),?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt ((μ.real Set.univ+1)/ε)
  have ht := (div_lt_iff₀ hε).mp hN
  let S (n : ℕ) (a : α) := ∑ b ∈ range N, F n b a
  let E (n : ℕ) (a : α) := max (S n a-1) 0
  have hs (n : ℕ) : Integrable (S n) μ :=
    integrable_finsetSum _ (fun i _ => hi n i)
  have hev (n : ℕ) : Integrable (E n) μ :=
    ((hs n).sub (integrable_const (1:ℝ))).pos_part
  have hb : Tendsto (fun n => ∫ a, E n a ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (μ:=μ) (G:=ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun _ => (N:ℝ))
      (fun n => (hev n).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      filter_upwards with a
      have h : S n a ≤ N := by
        calc S n a ≤ ∑ _ ∈ range N, (1:ℝ) := sum_le_sum (fun i _ => (hp n i a).2)
             _ = _ := by simp
      dsimp only [E]
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith) (by positivity)
    · filter_upwards [hc N] with a ha
      apply tendsto_const_nhds.congr'
      filter_upwards [ha] with n hn
      exact (max_eq_right (sub_nonpos.mpr hn)).symm
  filter_upwards [hb.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have hv : (N:ℝ) * (∫ a, F n 0 a ∂μ) ≤ μ.real Set.univ + ∫ a, E n a ∂μ := by
    calc
      _ = ∫ a, S n a ∂μ := by
        unfold S
        rw [integral_finsetSum _ (fun b _ => hi n b)]
        simp [he n]
      _ ≤ ∫ a, (1+E n a) ∂μ := integral_mono (hs n) ((integrable_const _).add (hev n))
        (fun a => by change S n a ≤ 1+max (S n a-1) 0; linarith [le_max_left (S n a-1) (0:ℝ)])
      _ = _ := by rw [integral_add (integrable_const _) (hev n)];simp
  by_contra! h
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) N)]

end XXZ.Step70.Fusion
