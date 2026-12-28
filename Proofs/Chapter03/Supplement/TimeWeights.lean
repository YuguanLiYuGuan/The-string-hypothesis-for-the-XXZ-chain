import AFXCut

/-! Choice of the fixed initial truncation radius before induction, 03_gibbs.tex 432. -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace XXZ.AnnalsGibbs.TBA.Bridge.Clu
open Step61.Site.Fusion.Spin.Pass Product Gibbs Gibbs.Bond Gibbs.Centered
variable {N : ℕ} {J : ℝ} {h : ℕ → Physical N} {l : ℕ}

/-- The full unweighted series of recurrence coefficients sums to less than one. -/
theorem gap_radius (hj : 0 ≤ J) : ∃ r : ℕ,
    errC J * (2:ℝ)⁻¹ ^ r ≤ gain J / 2 ∧
    ∃ A : ℝ, HasSum (fun i : ℕ => 12 * errC J * (2:ℝ)⁻¹ ^ (r+i)) A ∧
      (1 - gain J / 2) + A < 1 := by
  obtain ⟨r,_,_,_,_,_,hr,-⟩ := constants hj
  have h : 0 ≤ errC J * (2:ℝ)⁻¹ ^ r := mul_nonneg (errC_nonneg hj) (by positivity)
  refine ⟨r,by linarith,24 * errC J * (2:ℝ)⁻¹ ^ r,?_,?_⟩
  · have hg := (hasSum_geometric_of_lt_one (show 0 ≤ (2:ℝ)⁻¹ by norm_num)
      (by norm_num)).mul_left (12 * errC J * (2:ℝ)⁻¹ ^ r)
    simp only [pow_add, ← mul_assoc]
    norm_num at hg ⊢
    convert hg using 1
    ring
  · linarith [gain_pos J]

#print axioms gap_radius
end XXZ.AnnalsGibbs.TBA.Bridge.Clu

