import XXZ.PhaseFourMinorLower
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Bounding the entries of the completed matrix and of its inverse. -/
noncomputable section
open Matrix Finset
namespace XXZ.Step70.Volume
variable {m b N r : Type} [Fintype N] {𝕜 : Type} [NormedField 𝕜]

theorem sandwich {V : Matrix m N 𝕜} {U : Matrix N b 𝕜} {J : Matrix N N 𝕜}
    {i : m} {j : b} {u v w : ℝ} (hl : ∀ a, ‖V i a‖ ≤ v)
    (hj : Entry J w) (hr : ∀ a, ‖U a j‖ ≤ u) :
    ‖(V * J * U) i j‖ ≤ (Fintype.card N:ℝ)^2 * w * v * u := by
  have h (k : N) : ‖(V * J) i k‖ ≤ Fintype.card N * (v * w) := by
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    have eq (a : N) : ‖V i a * J a k‖ ≤ v*w := by
      rw [norm_mul]
      exact mul_le_mul (hl a) (hj a k) (norm_nonneg _) ((norm_nonneg _).trans (hl a))
    simpa using Finset.sum_le_sum (s:=univ) (fun a _ => eq a)
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have eq (a : N) : ‖(V * J) i a * U a j‖ ≤ (Fintype.card N * (v * w))*u := by
    rw [norm_mul]
    exact mul_le_mul (h a) (hr a) (norm_nonneg _) ((norm_nonneg _).trans (h a))
  convert Finset.sum_le_sum (s:=univ) (fun a _ => eq a) using 1
  simp
  ring

def compCost (N : Type) [Fintype N] (R H : ℝ) := 1 + (Fintype.card N:ℝ)^2 * R * H

variable [Fintype m] [DecidableEq m] [Fintype b] [DecidableEq b]

theorem upper (J : Matrix N N 𝕜) (U : Matrix N m 𝕜) (U' : Matrix N b 𝕜)
    (V : Matrix m N 𝕜) (V' : Matrix b N 𝕜) (u v : m → ℝ)
    {R H : ℝ} (hr : 0 ≤ R) (hh : 1 ≤ H)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hj : Entry J R) (h₁ : ∀ i j, ‖(V*J*U) i j‖ ≤ v i * u j)
    (h₂ : ∀ i a, ‖V i a‖ ≤ v i*H) (h₃ : ∀ a j, ‖U a j‖ ≤ u j*H)
    (h₄ : Entry V' 1) (h₅ : Entry U' 1) :
    ‖(fromRows V V' * J * fromCols U U').det‖ ≤
      ((Fintype.card m + Fintype.card b).factorial:ℝ) *
        ((∏ i, v i)*compCost N R H^Fintype.card b *
        ((∏ j, u j)*compCost N R H^Fintype.card b)) := by
  rw [fromRows_mul, fromRows_mul_fromCols]
  apply two_weights _ _ _ _ _ _ _ _ h₁
  · intro i j
    apply (sandwich (h₂ i) hj (fun a => h₅ a j)).trans
    unfold compCost
    linarith only [hv i]
  · intro i j
    apply (sandwich (h₄ i) hj (fun a => h₃ a j)).trans
    unfold compCost
    linarith only [hu j]
  · intro i j
    apply (sandwich (h₄ i) hj (fun a => h₅ a j)).trans
    let d := (Fintype.card N:ℝ)^2*R
    have hd : 0 ≤ d := by unfold d; positivity
    have ht : d ≤ d*H := le_mul_of_one_le_right hd hh
    have hz : 1 ≤ 1+d*H := le_add_of_nonneg_right (hd.trans ht)
    exact (show d * 1 * 1 ≤ 1 + d * H by linarith).trans
      (le_mul_of_one_le_right (le_trans zero_le_one hz) hz)

end XXZ.Step70.Volume
end

