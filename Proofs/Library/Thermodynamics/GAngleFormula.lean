import XXZ.PhaseFourGAngleCot

/-! Step 70, Theorem 1 (3), with derivatives taken with respect to α. -/
noncomputable section
open Set Real Filter
open scoped Topology
namespace XXZ.Step70.Angles

theorem squareSeries_pair {u v s : ℕ} (hu : 0 < u) (hv : 0 < v) (he : u+v = s) :
    squareSeries u s + squareSeries v s =
      π^2 / ((s:ℝ)^2 * sin (π*u/s)^2) - 1 / (u:ℝ)^2 - 1 / (v:ℝ)^2 := by
  have hs : 0 < s := by omega
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  have e : (u:ℝ)+v = s := by exact_mod_cast he
  have hx : (u:ℝ)/s ∈ Ioo (0:ℝ) 1 := ⟨by positivity, (div_lt_one hs').mpr (by linarith)⟩
  have h₁ : 1 - (u:ℝ)/s = v/s := by field_simp; linarith
  unfold squareSeries
  rw [← (summable_square hs).tsum_add (summable_square hs)]
  calc
    _ = (∑' n : ℕ, (1 / ((u:ℝ)/s+(n+1:ℝ))^2 + 1 / ((n+2:ℝ)-(u:ℝ)/s)^2)) / (s:ℝ)^2 := by
      rw [← tsum_div_const]
      apply tsum_congr
      intro n
      rw [show (n+2:ℝ)-(u:ℝ)/s = (v:ℝ)/s+(n+1:ℝ) by linarith only [h₁]]
      unfold frac
      field_simp
    _ = _ := by
      rw [reciprocal_squares hx, h₁, ← mul_div_assoc]
      have hsin : 0 < sin (π*(u:ℝ)/s) := by
        rw [mul_div_assoc]
        exact sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx.1) (mul_lt_of_lt_one_right pi_pos hx.2)
      field_simp

theorem jump_formula {u v s : ℕ} (hu : 0 < u) (hv : 0 < v) (he : u+v = s) :
    jump u v = 2 * (s:ℝ) * (2 - 2 * π / s * cot (π / s)) *
      (π^2 / ((s:ℝ)^2 * sin (π*u/s)^2) - 1 / (u:ℝ)^2 - 1 / (v:ℝ)^2) := by
  have hs : 0 < s := by omega
  rw [jump_series hu hv, ← Nat.cast_add, he, J_eq (by positivity), squareSeries_pair hu hv he,
      ← mul_div_assoc, mul_one, ← mul_div_assoc, mul_one]

theorem jump_free : jump 1 1 = 2*π^2 - 16 := by
  rw [jump_formula (s:=2) (by decide) (by decide) (by decide)]
  norm_num [Real.cot_eq_cos_div_sin]
  ring

theorem jump_at_reduced_formula {x : ℝ} {r s : ℕ} (hx : x ∈ Ioo (0:ℝ) 1)
    (hs : 0 < s) (he : x * s = r) (hr : Nat.Coprime r s) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u+v = s ∧ r*u ≡ 1 [MOD s] ∧
      ∃ L R, HasDerivWithinAt G L (Iio x) x ∧ HasDerivWithinAt G R (Ioi x) x ∧
        R-L = 2 * (s:ℝ) * (2 - 2 * π / s * cot (π / s)) *
          (π^2 / ((s:ℝ)^2 * sin (π*u/s)^2) - 1 / (u:ℝ)^2 - 1 / (v:ℝ)^2) ∧
        0 < R-L := by
  obtain ⟨u,v,hu,hv,he',hi,L,R,hL,hR,hj,hp⟩ := jump_at_reduced hx hs he hr
  exact ⟨u,v,hu,hv,he',hi,L,R,hL,hR,hj.trans (jump_formula hu hv he'),hj.symm ▸ hp⟩

end XXZ.Step70.Angles
