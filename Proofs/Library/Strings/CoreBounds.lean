import StringsIX.CoreUnit
import StringsIX.CoreOriginal

/-! Both weighted estimates and the operator estimate on the actual
interior blocks. Fields in a fixed compact neighbourhood are allowed. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Inversion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm.Line
open Complex Filter Matrix Finset Product XXZ.StringsIX.Returns Reorder.Fusion
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {c : Model} {n m : ℕ}

open Terminal
variable {b z Δ : ℝ}

theorem interior_bounds (h : c.strip) (b z Δ : ℝ) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ᶠ w : ℝ in 𝓝 z,
      ∀ n (r : Bool) (i j : c.Core),
        let A := c.coreRow (order r n) i j
        ‖A‖ ≤ B ∧ freeNorm (rootAt b w Δ) A + freeNorm (rootAt b w Δ) Aᴴ ≤
          B * Real.exp (-γ*n) := by
  obtain ⟨D,hD,hc⟩ := c.coefficient_bound
  obtain ⟨K,hK,hk⟩ := unit_bound h
  obtain ⟨C,g,hC,hg,hh⟩ := unit_decay h b z Δ
  refine ⟨D*(K+C),g,by positivity,hg,?_⟩
  filter_upwards [hh] with w hw n r i j
  obtain ⟨v,hv,he⟩ := normalized_interior h.1 i j
  have hV := (le_of_eq hv).trans (hc i j)
  dsimp only
  rw [he]
  refine ⟨?_,?_⟩
  · rw [norm_smul]
    exact mul_le_mul hV ((hk n _ i j).trans (le_add_of_nonneg_right hC.le)) (norm_nonneg _) hD.le
  rw [Matrix.conjTranspose_smul,freeNorm_smul,freeNorm_smul,norm_star,← mul_add,mul_assoc D]
  refine mul_le_mul hV ((hw n r i j).trans ?_) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hD.le
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK.le) (Real.exp_pos _).le

theorem full_interior_bounds (h : c.strip) (b z Δ : ℝ) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ᶠ w : ℝ in 𝓝 z,
      ∀ n (r : Bool) (i j : c.Height), c.innerHeight i → c.innerHeight j →
        let A := c.run₀ r i j n
        ‖A‖ ≤ B ∧ freeNorm (rootAt b w Δ) A + freeNorm (rootAt b w Δ) Aᴴ ≤
          B * Real.exp (-γ*n) := by
  obtain ⟨B,g,hB,hg,H⟩ := interior_bounds h b z Δ
  refine ⟨B,g,hB,hg,?_⟩
  filter_upwards [H] with w hw n r i j hi hj
  obtain ⟨i,rfl⟩ := enter_onto hi
  obtain ⟨j,rfl⟩ := enter_onto hj
  dsimp only
  rw [original_interior]
  exact hw n r i j

theorem short_from_decay {A : Product.State} {B g : ℝ} (hg : 0 < g)
    (h : ∀ᶠ w in 𝓝 z, ∀ n, freeNorm (rootAt b w Δ) (A n) ≤ B*Real.exp (-g*n)) :
    short b z Δ A := by
  intro f hf
  refine ⟨B^2,?_⟩
  filter_upwards [hf.eventually h] with n hn
  have h₀ := hn n
  have h₁ : 0 ≤ B := nonneg_of_mul_nonneg_left
    ((Real.sqrt_nonneg _).trans h₀) (Real.exp_pos _)
  have h₂ : Real.exp (-g*n) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
  exact (Real.sqrt_le_iff.mp
    (h₀.trans (mul_le_of_le_one_right h₁ h₂))).2

theorem interior_short (h : c.strip) (b z Δ : ℝ) (r : Bool)
    {i j : c.Height} (hi : c.innerHeight i) (hj : c.innerHeight j) :
    testPass r (c.run₀ r i j) b z Δ := by
  obtain ⟨B,g,hB,hg,H⟩ := full_interior_bounds h b z Δ
  refine short_from_decay (B:=B) hg ?_
  filter_upwards [H] with w hw n
  have h₁ := (hw n r i j hi hj).2
  split
  · exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans h₁
  exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans h₁

#print axioms interior_bounds
#print axioms full_interior_bounds
#print axioms interior_short
end XXZ.StringsIX.Resonance.Model
end
