import XXZ.Paper93BHREntries
import XXZ.Paper93BHRSum

/-! Proposition 3.6, equation (realbounds), with one constant for all
positive lengths, regular points in a compact set and homogeneous solutions. -/
noncomputable section
open Real Set
open scoped Matrix.Norms.Operator
namespace XXZ.Paper93B.HR
open Step37.FcWronskian Step65.Det Step65.Orbits.Annulus

theorem regular_iff {n : ℕ} {x : ℝ} (hx : x ∈ Ioo (-2:ℝ) 2) :
    Flat.Regular n (x:ℂ) ↔ x ∉ GB.exceptions n := by
  refine ⟨fun h he => ?_,regular_parameter hx⟩
  simp only [GB.exceptions,Finset.mem_insert] at he
  rcases he with h₁|h₂|h₃
  · exact (ne_of_gt hx.1) h₁
  · exact (ne_of_lt hx.2) h₂
  obtain ⟨s,hs,hn⟩ := Finset.mem_biUnion.mp h₃
  obtain ⟨r,hr,hrs,hc,he⟩ := Arithmetic.Near.nodes_mem hn
  have ht := Finset.mem_range.mp hs
  apply h.2.2 s (by omega) (by omega)
  rw [Step65.Angle.psi,Polynomial.eval_prod]
  have hi : r ∈ Step65.Angle.numerators s :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrs,hc.symm⟩
  apply Finset.prod_eq_zero hi
  rw [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,he]
  exact sub_self _

theorem regular_bounds {I : Set ℝ} (hi : IsCompact I) (hs : I ⊆ Ioo (-2:ℝ) 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x ∈ I, x ∉ GB.exceptions n →
      ∀ w : Index n → ℂ, site n ((x:ℂ)/2) w = Polynomial.X^(2*n) →
      (J ((x:ℂ)/2) w).det ≠ 0 ∧
      euclidean (Q n w) + euclidean (T n w) +
        ‖Matrix.toEuclideanCLM (𝕜:=ℂ) (J ((x:ℂ)/2) w)‖ +
        ‖Matrix.toEuclideanCLM (𝕜:=ℂ) ((J ((x:ℂ)/2) w)⁻¹)‖ ≤
        exp (C*n)*max 1 (GB.gap n x)⁻¹ := by
  obtain ⟨C,hC,h⟩ := regular_entries hi hs
  refine ⟨648+C,by positivity,?_⟩
  intro n hn x hx he w hw
  obtain ⟨hu,hj,hd⟩ := h n hn x hx he w hw
  have hx' : ‖(x:ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨(hs hx).1.le,(hs hx).2.le⟩
  have hk : 1 ≤ exp (C*n)*max 1 (GB.gap n x)⁻¹ :=
    one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr (by positivity)) (le_max_left _ _)
  refine ⟨hj,(sum_bound hn hx' hk hu hd).trans_eq ?_⟩
  rw [←mul_assoc,←exp_add,add_mul]

end XXZ.Paper93B.HR
