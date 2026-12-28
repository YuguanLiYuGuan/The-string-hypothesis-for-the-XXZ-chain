import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Marginals of words in an arbitrary finite chain. Inequalities are
applied at the current cut, with the same cost for all prefix lengths. -/
noncomputable section
namespace XXZ.StringsIX.Thermo
open Finset
abbrev Word (n : ℕ) := Fin n → Bool
abbrev Law := ∀ n : ℕ, Word n → ℝ
variable {p : Law} {i j k : ℕ} {C : ℝ}
set_option maxHeartbeats 1300000

def cat (i j : ℕ) : Word (i+j) ≃ Word i × Word j where
  toFun v := (fun a => v (a.castAdd j),fun b => v (b.natAdd i))
  invFun t := Fin.append t.1 t.2
  left_inv v := Fin.append_castAdd_natAdd
  right_inv t := by simp [Fin.append_left,Fin.append_right]

theorem split_sum (f : Word (i+j) → ℝ) :
    (∑ a, f a) = ∑ x : Word i, ∑ y : Word j, f (Fin.append x y) := by
  rw [← Equiv.sum_comp (cat i j).symm f, Fintype.sum_prod_type]
  rfl

structure Control (p : Law) (C : ℝ) : Prop where
  pos : 0 < C
  nonneg : ∀ n x, 0 ≤ p n x
  total : ∀ n, ∑ x, p n x = 1
  lo : ∀ {i j} (u : Word i) (v : Word j),
    p i u * p j v ≤ C * p (i+j) (Fin.append u v)
  hi : ∀ {i j} (u : Word i) (v : Word j),
    p (i+j) (Fin.append u v) ≤ C * (p i u * p j v)

def pre (p : Law) (k : ℕ) (x : Word i) := ∑ y : Word k, p (i+k) (Fin.append x y)

theorem pre_sum (p : Law) (x : Word i) :
    (∑ y : Word j, pre p k (Fin.append x y)) = pre p (j+k) x := by
  unfold pre
  rw [split_sum (i:=j) (j:=k)]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  rw [Fin.append_assoc]
  exact (show ∀ {a b : ℕ} (h : a=b) (w : Word b), p a (w ∘ Fin.cast h) = p b w by
    rintro a b rfl w; rfl) _ _

theorem Control.pre_nonneg (h : Control p C) (x : Word i) (k : ℕ) : 0 ≤ pre p k x :=
  sum_nonneg fun _ _ => h.nonneg _ _

theorem Control.pre_norm (h : Control p C) (i k : ℕ) : (∑ x : Word i, pre p k x) = 1 :=
  (split_sum (p (i+k))).symm.trans (h.total _)

theorem Control.pre_cost (h : Control p C) (x : Word i) (k : ℕ) :
    p i x ≤ C * pre p k x ∧ pre p k x ≤ C * p i x := by
  have hl := sum_le_sum (s:=univ) (fun y : Word k => fun _ => h.lo x y)
  have hu := sum_le_sum (s:=univ) (fun y : Word k => fun _ => h.hi x y)
  simp only [← mul_sum,h.total,mul_one] at hl hu
  exact ⟨hl,hu⟩

theorem Control.block (h : Control p C) (x : Word i) (y : Word j) (k : ℕ) :
    pre p (j+k) x * p j y ≤ C^3 * pre p k (Fin.append x y) ∧
    pre p k (Fin.append x y) ≤ C^3 * (pre p (j+k) x * p j y) := by
  have hc := h.pos.le
  have hy := h.nonneg _ y
  obtain ⟨a,b⟩ := h.pre_cost x (j+k)
  obtain ⟨d,e⟩ := h.pre_cost (Fin.append x y) k
  constructor
  · calc
      _ ≤ (C * p i x) * p j y := mul_le_mul_of_nonneg_right b hy
      _ = C * (p i x * p j y) := mul_assoc .. 
      _ ≤ C * (C * (C * pre p k (Fin.append x y))) := by
        exact mul_le_mul_of_nonneg_left ((h.lo x y).trans (mul_le_mul_of_nonneg_left d hc)) hc
      _ = _ := by ring
  · calc
      _ ≤ C * p (i+j) (Fin.append x y) := e
      _ ≤ C * (C * (p i x * p j y)) := mul_le_mul_of_nonneg_left (h.hi x y) hc
      _ ≤ C * (C * ((C * pre p (j+k) x) * p j y)) := by gcongr
      _ = _ := by ring

#print axioms pre_sum
#print axioms Control.block
end XXZ.StringsIX.Thermo
end
