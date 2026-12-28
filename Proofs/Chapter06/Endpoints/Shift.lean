import AFZInv
import AFYSite
import Bridge.SixChainEnd
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Set Filter MeasureTheory Metric Raw
open scoped Topology Real ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

open Plane Ang Har XXZ.AnnalsGibbs.TBA.Trunc
namespace EndChart

theorem axis_shift {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : 0 < t)
    (i : ℕ) (hi : i = 0 ∨ i = 1 ∨ i = j+1 ∨ i = j+2*1) :
    (rowSh t j / 2 + i * (t * Complex.I)).im ≠ 0 := by
  have hp : 0 < (j:ℝ) * t := mul_pos (by exact_mod_cast hj) ht
  have eq : (rowSh t j / 2 + i * (t * Complex.I)).im =
      -(((j:ℝ)+2)*t)/2 + i*t := by simp [rowSh, div_eq_mul_inv]
  rw [eq]
  intro h
  rcases hi with rfl|rfl|rfl|rfl <;> push_cast at h <;> linarith

private theorem sin_site {a b : ℝ} (hs : Real.sin (a/2) ≠ 0) (m : ℤ)
    (h : b = a + 2*m*π) : Real.sin (b/2) ≠ 0 := by
  rw [h,show (a+2*m*π)/2 = a/2 + m*π by ring,Real.sin_add_int_mul_pi]
  exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) hs

private theorem from_sin {i : ℕ} {a α : ℝ}
    (hs : Real.sin ((a + 2*i*(π*α))/2) ≠ 0) :
    Complex.sinh ((a * Complex.I)/2 + i*((π*α : ℝ) * Complex.I)) ≠ 0 := by
  convert (sinh_site_ne hs).1 using 2
  push_cast; ring

variable {α : ℝ} {J : ℕ∞} {j : ℕ}

theorem ordinary_shift (hL : IsLen α J) (hj : 1 ≤ j) (h2 : (j:ℕ∞) ≤ J)
    (i : ℕ) (hi : i = 0 ∨ i = (row α j).v ∨ i = (row α j).u + (row α j).v ∨
      i = (row α j).u + 2*(row α j).v) :
    Complex.sinh (rowTau α j / 2 + i*((π*α : ℝ) * Complex.I)) ≠ 0 := by
  obtain ⟨ht,ho⟩ := plane_site_ne hL hj h2
  obtain ⟨m,hm⟩ := (Plane.phase_int α j).1
  apply from_sin
  change Real.sin ((-hgtO α j + 2*(i:ℝ)*(π*α))/2) ≠ 0
  rcases hi with rfl|rfl|rfl|rfl
  · simpa [neg_div] using ho
  · rw [show -hgtO α j + 2*((row α j).v:ℝ)*(π*α) = -hgtT α j by unfold hgtO hgtT; ring,
        neg_div, Real.sin_neg]
    exact neg_ne_zero.mpr ht
  · apply sin_site ht (m-1)
    unfold hgtO hgtT
    push_cast
    linear_combination (2*π)*hm
  · apply sin_site ho (m-1)
    unfold hgtO
    push_cast
    linear_combination (2*π)*hm

theorem terminal_shift (h : Complete α j) (b : Bool)
    (i : ℕ) (hi : i = 0 ∨ i = (lastTy α j b).2.1 ∨
       i = (lastTy α j b).2.1 + (lastTy α j b).2.2) :
    Complex.sinh ((lastTy α j b).1 / 2 + i*((π*α : ℝ) * Complex.I)) ≠ 0 := by
  have ht := (plane_site_ne h.isLen h.one_le le_rfl).1
  have hn : Real.sin (-hgtT α j / 2) ≠ 0 := by
    rw [neg_div,Real.sin_neg]; exact neg_ne_zero.mpr ht
  obtain ⟨⟨m,hm⟩,⟨n,hn'⟩⟩ := Plane.phase_int α j
  rw [← show (row α j).A = (row α j).c from sub_eq_zero.mp h.d_last] at hn'
  cases b <;> simp only [lastTy,lastTau,lastTauV] at hi ⊢ <;> apply from_sin <;>
    rcases hi with rfl|rfl|rfl
  · simpa [tU,hgtT] using hn
  · apply sin_site ht (m-1)
    unfold hgtT tU
    push_cast
    linear_combination (2*π)*hm
  · apply sin_site hn (m+n)
    unfold hgtT tU
    push_cast
    linear_combination (2*π)*hm + (2*π)*hn'
  · apply sin_site ht (m-1)
    unfold hgtT tU
    push_cast
    linear_combination (2*π)*hm
  · apply sin_site hn (m+n)
    unfold hgtT tU
    push_cast
    linear_combination (2*π)*hm + (2*π)*hn'
  · apply sin_site ht (2*m+n-1)
    unfold hgtT tU
    push_cast
    linear_combination (4*π)*hm + (2*π)*hn'

#print axioms terminal_shift
#print axioms ordinary_shift
#print axioms axis_shift
end EndChart

end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
