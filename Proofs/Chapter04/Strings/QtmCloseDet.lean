import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! Coordinates of a periodic array of two-by-two minors.
Only the first adjacent minor is inverted. This is sufficient to
identify the monodromy and propagate the coefficient from v=1. -/
noncomputable section
namespace XXZ.StringsIX.QtmClose
open Matrix
set_option maxHeartbeats 420000

abbrev Pair := Fin 2 → ℂ
abbrev PlaneMap := Matrix (Fin 2) (Fin 2) ℂ
def area (x y : Pair) := x 0 * y 1 - x 1 * y 0

theorem area_apply (A : PlaneMap) (x y : Pair) :
    area (A *ᵥ x) (A *ᵥ y) = A.det * area x y := by
  simp only [area,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.det_fin_two]
  ring

theorem area_trace (A : PlaneMap) (x y : Pair) :
    area x (A *ᵥ y) - area y (A *ᵥ x) = A.trace * area x y := by
  simp only [area,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.trace_fin_two]
  ring

theorem area_ext {x y u v : Pair} (h : area x y ≠ 0)
    (hx : area x u = area x v) (hy : area y u = area y v) : u = v := by
  funext i
  apply mul_left_cancel₀ h
  unfold area at hx hy ⊢
  fin_cases i
  · change _ * u 0 = _ * v 0
    linear_combination y 0 * hx - x 0 * hy
  change _ * u 1 = _ * v 1
  linear_combination y 1 * hx - x 1 * hy

structure Orbit (F : ℕ → ℕ → ℂ) (s : ℕ) : Prop where
  pos : 1 ≤ s
  nonzero : F 0 1 ≠ 0
  diagonal : ∀ i, F i i = 0
  period : ∀ i j, i ≤ j → F (s+i) (s+j) = F i j
  plucker : ∀ i j k l, i ≤ j → j ≤ k → k ≤ l →
    F i k * F j l = F i l * F j k + F k l * F i j

def vector (F : ℕ → ℕ → ℂ) (i : ℕ) : Pair :=
  if i = 0 then ![0,-1] else ![F 0 i, F 1 i / F 0 1]

def monodromy (F : ℕ → ℕ → ℂ) (s : ℕ) : PlaneMap :=
  !![F 0 (s+1)/F 0 1, -F 0 s; F 1 (s+1)/F 0 1^2, -(F 1 s/F 0 1)]

namespace Orbit
variable {F : ℕ → ℕ → ℂ} {s : ℕ} (h : Orbit F s)
include h

theorem minors {i j : ℕ} (hij : i ≤ j) : area (vector F i) (vector F j) = F i j := by
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j; simp [vector,area,h.diagonal]
    simp [vector,area,hj]
  have hj : j ≠ 0 := by omega
  have hn := h.nonzero
  simp [area,vector,hi,hj]
  field_simp
  linear_combination h.plucker 0 1 i j (by decide) (by omega) hij

theorem det_one : (monodromy F s).det = 1 := by
  have ht := h.period 0 1 (by decide)
  rw [Nat.add_zero] at ht
  have he := h.plucker 0 1 s (s+1) (by decide) h.pos (by omega)
  rw [ht] at he
  have hn := h.nonzero
  rw [Matrix.det_fin_two]
  change F 0 (s+1)/F 0 1 * -(F 1 s/F 0 1) - -F 0 s * (F 1 (s+1)/F 0 1^2) = 1
  field_simp
  linear_combination he

theorem first : monodromy F s *ᵥ vector F 0 = vector F s := by
  have hs := h.pos
  funext i
  fin_cases i <;> simp [vector,monodromy,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
    show s ≠ 0 by omega]

theorem second : monodromy F s *ᵥ vector F 1 = vector F (s+1) := by
  have hn := h.nonzero
  funext i
  fin_cases i <;> simp [vector,monodromy,Matrix.mulVec,dotProduct,Fin.sum_univ_two,h.diagonal]
    <;> field_simp

theorem shift {j : ℕ} (hj : 1 ≤ j) : monodromy F s *ᵥ vector F j = vector F (s+j) := by
  have ht := h.period 0 1 (by decide)
  have hp := h.period 0 j (Nat.zero_le j)
  rw [Nat.add_zero] at ht hp
  have hn : area (vector F s) (vector F (s+1)) ≠ 0 := by
    rw [h.minors (show s ≤ s+1 by omega),ht]
    exact h.nonzero
  apply area_ext hn
  · rw [h.minors (show s ≤ s+j by omega),← h.first,area_apply,h.det_one,one_mul,
      h.minors (Nat.zero_le j),hp]
  rw [h.minors (show s+1 ≤ s+j by omega),← h.second,area_apply,h.det_one,one_mul,
    h.minors hj,h.period 1 j hj]

theorem by_trace {v : ℕ} (hv : 1 ≤ v) (hvs : v ≤ s) :
    F 0 (s+v) - F v s = (monodromy F s).trace * F 0 v := by
  have ht := area_trace (monodromy F s) (vector F 0) (vector F v)
  rwa [h.shift hv,h.first,h.minors (Nat.zero_le _),h.minors hvs,h.minors (Nat.zero_le _)] at ht

theorem trace_value {r : ℂ} (hb : F 0 (s+1) = F 1 s + r*F 0 1) :
    (monodromy F s).trace = r := by
  apply mul_right_cancel₀ h.nonzero
  rw [← h.by_trace le_rfl h.pos,hb,add_sub_cancel_left]

theorem propagate {r : ℂ} (hb : F 0 (s+1) = F 1 s + r*F 0 1) {v : ℕ}
    (hv : 1 ≤ v) (hvs : v ≤ s) : F 0 (s+v) = F v s + r*F 0 v := by
  rw [add_comm (F v s),← sub_eq_iff_eq_add,h.by_trace hv hvs,h.trace_value hb]

end Orbit
#print axioms XXZ.StringsIX.QtmClose.Orbit.minors
#print axioms XXZ.StringsIX.QtmClose.Orbit.det_one
#print axioms XXZ.StringsIX.QtmClose.Orbit.shift
#print axioms XXZ.StringsIX.QtmClose.Orbit.by_trace
#print axioms XXZ.StringsIX.QtmClose.Orbit.propagate
end XXZ.StringsIX.QtmClose
end
