import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Basic
import Mathlib.Order.Basic

/-! §6.1. Work on one orbit, either finite or infinite. Label an arc
by its initial edge x and its number u of interior vertices. A copy k of
a vertex can occur on at most one such arc and at only one place on it.
No choice of where to cut a cyclic orbit is needed. -/
namespace XXZ.StringsIX.Assign
open Function
variable {V H : Type*} [Preorder H]
variable {f : V → V} {q : V → ℕ} {h : V → H}
variable {x y : V} {u v i j k : ℕ}

structure Copy (f : V → V) (q : V → ℕ) (h : V → H) (x : V) (u k : ℕ) : Prop where
  inside : ∀ i : ℕ, 0 < i → i ≤ u → k ≤ q (f^[i] x)
  strict : ∀ i : ℕ, 0 < i → i < u → h (f^[i] x) < h x
  left : q x < k ∨ ∀ z, h z ≤ h x
  right : q (f^[u+1] x) < k ∨ ∀ z, h z ≤ h (f^[u] x)

theorem Copy.no_left (c : Copy f q h x u k) (d : Copy f q h y v k)
    (hf : Injective f) (he : f^[i] x = f^[j] y)
    (hi : i ≤ u) (hj : 0 < j) (hij : j < i) : False := by
  have hh : f^[i-j] x = y := by
    apply (hf.iterate j)
    rw [← iterate_add_apply,Nat.add_sub_of_le hij.le,he]
  rcases d.left with hq|hm
  · apply hq.not_ge
    rw [← hh]
    exact c.inside (i-j) (by omega) (by omega)
  · have h' := c.strict (i-j) (by omega) (by omega)
    rw [hh] at h'
    exact h'.not_ge (hm x)

theorem Copy.len_le (c : Copy f q h x u k) (d : Copy f q h x v k)
    (hv : 0 < v) : u ≤ v := by
  apply le_of_not_gt
  intro hgt
  rcases d.right with hq|hm
  · exact hq.not_ge (c.inside (v+1) (by omega) hgt)
  · exact (c.strict v hv hgt).not_ge (hm x)

theorem Copy.unique (c : Copy f q h x u k) (d : Copy f q h y v k)
    (hf : Injective f) (he : f^[i] x = f^[j] y)
    (hi : 0 < i) (hi' : i ≤ u) (hj : 0 < j) (hj' : j ≤ v) :
    x = y ∧ u = v ∧ i = j := by
  have heq : i = j :=
    le_antisymm (le_of_not_gt (c.no_left d hf he hi' hj))
      (le_of_not_gt (d.no_left c hf he.symm hj' hi))
  subst j
  have hxy := hf.iterate i he
  subst y
  exact ⟨rfl,le_antisymm (c.len_le d (hi.trans_le hj')) (d.len_le c (hi.trans_le hi')),rfl⟩

#print axioms Copy.unique
end XXZ.StringsIX.Assign
