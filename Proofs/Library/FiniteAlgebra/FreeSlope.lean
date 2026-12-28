import Mathlib

/-! Step 60, free point §6. Bound the solutions of (7) at every
embedding. Only upper bounds for the squared nodes and the inverse
separations, and a lower bound for their norms, enter this estimate. -/
noncomputable section
open Finset
namespace XXZ.Step60.Free

variable {m : ℕ} {H : ℝ}

def SlopeEquations (l ell : Fin m → ℂ) : Prop :=
  ∀ j, l j * (ell j)^2 =
    ∑ k ∈ univ.erase j, (l j * ell j - l k * ell k) / (l j - l k)

structure Nodes (H : ℝ) (l : Fin m → ℂ) : Prop where
  size : 2*(m:ℝ) ≤ H
  lower : ∀ j, 1 ≤ ‖l j‖
  upper : ∀ j, ‖l j‖ ≤ H^2
  sep : ∀ i j, i ≠ j → ‖l i - l j‖⁻¹ ≤ H^2

theorem slope_bound {l ell : Fin m → ℂ} (hl : Nodes H l) (he : SlopeEquations l ell)
    (i : Fin m) : ‖l i * ell i‖ ≤ H^5 := by
  have hH : 0 ≤ H := le_trans (by positivity) hl.size
  let f := fun k => l k * ell k
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun k => ‖f k‖) ⟨i,mem_univ _⟩
  have hm (k : Fin m) : ‖f k‖ ≤ ‖f j‖ := hj k (mem_univ _)
  have hs : ‖l j * (ell j)^2‖ ≤ H^3 * ‖f j‖ := by
    rw [he]
    calc
      _ ≤ ∑ _k ∈ univ.erase j, 2 * ‖f j‖ * H^2 := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
        change ‖(f j - f k) / (l j - l k)‖ ≤ _
        rw [norm_div, div_eq_mul_inv]
        apply mul_le_mul _ (hl.sep j k (mem_erase.mp hk).1.symm) (by positivity) (by positivity)
        exact (norm_sub_le _ _).trans (by linarith [hm k])
      _ = (2*((univ.erase j).card : ℝ)) * H^2 * ‖f j‖ := by
        rw [sum_const,nsmul_eq_mul]
        ring
      _ ≤ H * H^2 * ‖f j‖ := by
        have h : ((univ.erase j).card : ℝ) ≤ m := by
          exact_mod_cast (by simp :
            (univ.erase j).card ≤ m)
        gcongr
        exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans hl.size
      _ = H^3 * ‖f j‖ := by ring
  have hsq : ‖f j‖^2 ≤ H^5 * ‖f j‖ := by
    calc
      _ = ‖l j‖ * ‖l j * (ell j)^2‖ := by
        simp only [f, norm_mul, norm_pow]
        ring
      _ ≤ H^2 * (H^3 * ‖f j‖) :=
        mul_le_mul (hl.upper j) hs (norm_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  apply (hm i).trans
  rcases (norm_nonneg (f j)).eq_or_lt with h|h
  · rw [← h]
    positivity
  rw [sq] at hsq
  exact le_of_mul_le_mul_right hsq h

theorem ell_bound {l ell : Fin m → ℂ} (hl : Nodes H l) (he : SlopeEquations l ell)
    (i : Fin m) : ‖ell i‖ ≤ H^5 := by
  refine le_trans ?_ (slope_bound hl he i)
  rw [norm_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) (hl.lower i)

theorem affine_bound {l ell : Fin m → ℂ} (hH : 2 ≤ H) (hl : Nodes H l)
    (he : SlopeEquations l ell) (i : Fin m) {C : ℕ} {u v : ℂ}
    (hu : ‖u‖ ≤ H^C) (hv : ‖v‖ ≤ H^C) :
    ‖u + v * ell i‖ ≤ H^(C+6) := by
  have hH' : 1 ≤ H := by linarith
  have hH0 := zero_le_one.trans hH'
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  calc
    _ ≤ H^C * H^5 + H^C * H^5 :=
      add_le_add (hu.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hH')))
        (mul_le_mul hv (ell_bound hl he i) (norm_nonneg _) (by positivity))
    _ = 2 * (H^C * H^5) := by ring
    _ ≤ H * (H^C * H^5) := mul_le_mul_of_nonneg_right hH (by positivity)
    _ = _ := by rw [pow_add]; ring

end XXZ.Step60.Free
