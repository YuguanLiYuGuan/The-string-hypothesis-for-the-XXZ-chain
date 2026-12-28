import XXZ.PhaseFourMinorSeries
import XXZ.PhaseFourMinorLower

/-! Separable approximation for arbitrarily many sampling points. -/
noncomputable section
open Finset Matrix
namespace XXZ.Step70.Volume.Series
variable {I J S : Type} [Fintype S]

def left [DecidableEq S] (x : I → ℂ) (c : S → ℂ) (p : I → S) (d : ℝ) (k : ℕ) :
    Matrix I (S × Fin k) ℂ := of fun i z =>
  if z.1 = p i then ((x i - c z.1)/d)^z.2.val else 0

def right (a y : J → ℂ) (c : S → ℂ) (d : ℝ) (k : ℕ) : Matrix (S × Fin k) J ℂ :=
  of fun z j => ((d:ℂ)/(y j-c z.1))^z.2.val * (a j/(y j-c z.1))

omit [Fintype S] in
theorem left_bound [DecidableEq S] {x : I → ℂ} {c : S → ℂ} {p : I → S} {d : ℝ}
    (hd : 0 < d) (hx : ∀ i, ‖x i-c (p i)‖ ≤ d) (k : ℕ) : Entry (left x c p d k) 1 := by
  rintro i ⟨s,j⟩
  rw [left,of_apply]
  dsimp only
  split_ifs with h
  · subst s
    rw [norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
    exact pow_le_one₀ (by positivity) ((div_le_one hd).mpr (hx i))
  simp

omit [Fintype S] in
theorem right_bound {a y : J → ℂ} {c : S → ℂ} {d K : ℝ}
    (hd : 0 < d) (hy : ∀ s j, 2*d ≤ ‖y j-c s‖) (ha : ∀ j, ‖a j‖ ≤ K)
    (k : ℕ) : Entry (right a y c d k) (K/d) := by
  rintro ⟨s,l⟩ j
  have hr : d ≤ ‖y j-c s‖ := by linarith [hy s j]
  simp only [right,of_apply,norm_mul,norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hd]
  apply le_trans (b:=1*(K/d))
  · have ht := pow_le_one₀ (div_nonneg hd.le (norm_nonneg _))
      ((div_le_one (hd.trans_le hr)).mpr hr) (n:=l.val)
    apply mul_le_mul ht _ (by positivity) zero_le_one
    exact div_le_div₀ ((norm_nonneg _).trans (ha j)) (ha j) hd hr
  rw [one_mul]

theorem approx [DecidableEq S] {a y : J → ℂ} {x : I → ℂ}
    {c : S → ℂ} {p : I → S} {d K : ℝ}
    (hd : 0 < d) (hx : ∀ i, ‖x i-c (p i)‖ ≤ d)
    (hy : ∀ s j, 2*d ≤ ‖y j-c s‖) (ha : ∀ j, ‖a j‖ ≤ K)
    (k : ℕ) : Entry (of (fun i j => a j/(y j-x i)) -
      left x c p d k * right a y c d k) ((1/2:ℝ)^k*(K/d)) := by
  intro i j
  rw [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single (p i)]
  · simp only [of_apply,left,right,ite_true]
    refine (error hd (hx i) (hy (p i) j) k (a j)).trans ?_
    gcongr
    exact ha j
  intro s hs
  simp [left,hs]

end XXZ.Step70.Volume.Series
end

