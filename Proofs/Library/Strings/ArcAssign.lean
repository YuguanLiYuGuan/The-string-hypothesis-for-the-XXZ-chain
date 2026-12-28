import StringsIX.ArcCopies
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin

/-! §6.1. Assign actual indexed copies to every string. Use a
dependent sum so a vertex with q = 0 has no inverse image at all. -/
namespace XXZ.StringsIX.Assign
open Function
variable {V H : Type*} [Preorder H] {f : V → V} {q : V → ℕ} {h : V → H}

structure Arc (f : V → V) (q : V → ℕ) (h : V → H) where
  x : V
  u : ℕ
  a : ℕ
  e : ℕ
  low : ∀ i : ℕ, 0 < i → i ≤ u → a ≤ q (f^[i] x)
  dom : ∀ i : ℕ, 0 < i → i < u → h (f^[i] x) < h x
  ends : (q x = e ∧ q (f^[u+1] x) = e) ∨
    (e = 0 ∧ (∀ y, h y ≤ h x) ∧ (∀ y, h y ≤ h (f^[u] x)))

namespace Arc
variable (A : Arc f q h)

def m := A.a - A.e

theorem copy (r : Fin A.m) : Copy f q h A.x A.u (A.e+r.val+1) := by
  have h' : r.val < A.a-A.e := r.isLt
  refine ⟨fun i hi hi' => le_trans (by omega : A.e+r.val+1 ≤ A.a) (A.low i hi hi'),
    A.dom,?_,?_⟩
  · rcases A.ends with h₁|h₂
    · left; rw [h₁.1]; omega
    · exact Or.inr h₂.2.1
  · rcases A.ends with h₁|h₂
    · left; rw [h₁.2]; omega
    · exact Or.inr h₂.2.2

def take (ij : Fin A.m × Fin A.u) : Σ x, Fin (q x) :=
  ⟨f^[ij.2.val+1] A.x, ⟨A.e+ij.1.val,
    (A.copy ij.1).inside _ (Nat.succ_pos _) ij.2.isLt⟩⟩

end Arc

variable {J : Type*} (A : J → Arc f q h)

def alloc (w : Σ i, Fin (A i).m × Fin (A i).u) : Σ x, Fin (q x) :=
  (A w.1).take w.2

theorem alloc_injective (hf : Injective f) (hd : Injective fun i => ((A i).x,(A i).u)) :
    Injective (alloc A) := by
  rintro ⟨i,r,k⟩ ⟨j,s,l⟩ h'
  have hv : f^[k.val+1] (A i).x = f^[l.val+1] (A j).x := congrArg Sigma.fst h'
  have he : (A i).e+r.val = (A j).e+s.val := congrArg (fun p : Σ x, Fin (q x) => p.2.val) h'
  have hs := (A j).copy s
  rw [← he] at hs
  obtain ⟨he₁,he₂,he₃⟩ := ((A i).copy r).unique hs hf hv (Nat.succ_pos _) k.isLt
    (Nat.succ_pos _) l.isLt
  have e := hd (Prod.ext he₁ he₂ : ((A i).x,(A i).u) = ((A j).x,(A j).u))
  subst j
  have hr : r = s := Fin.ext (Nat.add_left_cancel he)
  have hk : k = l := Fin.ext (Nat.add_right_cancel he₃)
  rw [hr,hk]

theorem capacity [Fintype V] [Fintype J] (hf : Injective f)
    (hd : Injective fun i => ((A i).x,(A i).u)) :
    ∑ i, (A i).m * (A i).u ≤ ∑ x, q x := by
  simpa only [Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin] using
    Fintype.card_le_of_injective _ (alloc_injective A hf hd)

theorem match_zeros {Z : Type*} [Fintype Z] (i : J) (hn : (A i).m ≤ Fintype.card Z) :
    Nonempty (Fin (A i).m ↪ Z) :=
  ⟨(Fin.castLEEmb hn).trans (Fintype.equivFin Z).symm.toEmbedding⟩

#print axioms alloc_injective
#print axioms capacity
#print axioms match_zeros
end XXZ.StringsIX.Assign
