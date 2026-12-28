import AnnalsGibbs.ClaudeTBASite
/-! Equation between (7.10) and (7.11) on the infinite table. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Axis

def rowDiff (t k : ℝ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  f i - (1 / (2 * Real.cosh (t*k))) * (f (i+1) + if 2 ≤ i then f (i-1) else 0)

theorem difference_at_successor {t : ℝ} (ht : 0 < t) (k : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    let a (j : ℕ) := Real.exp (-(j * t * |k|))
    let g (j : ℕ) := Gx t j k
    a i * rowDiff t k g i - g i * rowDiff t k a i = -1 + if 2 ≤ i then 1 else 0 := by
  simp only [rowDiff]
  have hu := Gx_wronskian ht hi k
  by_cases he : 2 ≤ i
  · simp only [ite_eq_left he]
    have hl := Gx_wronskian ht (i := i-1) (by omega) k
    rw [Nat.sub_add_cancel hi] at hl
    linear_combination hl - hu
  · simp only [ite_eq_right he]
    linear_combination -hu

#print axioms difference_at_successor
end XXZ.AnnalsGibbs.TBA.Axis
end
