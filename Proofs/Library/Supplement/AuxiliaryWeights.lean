import AFHAction

/-! Direct entry checks in the spin coordinates of §2. Here false
is spin up and true is spin down. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.IntegerGrid
open Lim Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Inversion.Reorder Bridge.AxPass Q.Generic Q.Generic.ABA
open Step61.Site.Fusion.Spin.Pass (Bits words)
open Matrix
variable {L M : ℕ}

open Step61.Site.Fusion.Spin (depth opposite)
open Step61.Site.Fusion.Spin.Pass (reversed)
variable {s : ℂ → ℂ} {m : ℕ}

theorem local_up (hs : s 0 = 0) (η v : ℂ) (k l : Fin (m+1)) (a : Bool) :
    locF s m η v (k,false) (l,a) =
    s (v + ((m - k.val : ℕ) : ℂ)*η) * (if k = l ∧ false = a then 1 else 0) +
    s (k.val*η) * (if k.val = l.val+1 ∧ true = a then 1 else 0) := by
  simp only [locF,Matrix.of_apply,depth,opposite,Bool.false_eq_true,ite_false,Prod.mk.injEq]
  by_cases h : k.val = 0
  · simp only [h,Nat.cast_zero,zero_mul,hs,zero_mul]
  · simp only [show (⟨k.val-1,by omega⟩ : Fin (m+1)) = l ↔ k.val = l.val+1 by
      rw [Fin.ext_iff]; dsimp; omega]

theorem local_down (hs : s 0 = 0) (η v : ℂ) (k l : Fin (m+1)) (a : Bool) :
    locF s m η v (k,true) (l,a) =
    s (v + k.val*η) * (if k = l ∧ true = a then 1 else 0) +
    s (((m - k.val : ℕ) : ℂ)*η) * (if k.val+1 = l.val ∧ false = a then 1 else 0) := by
  simp only [locF,Matrix.of_apply,depth,opposite,ite_true,Prod.mk.injEq,
    Nat.sub_sub_self (Nat.le_of_lt_succ k.isLt)]
  by_cases h : m = k.val
  · simp only [show m-k.val = 0 by omega,Nat.cast_zero,zero_mul,hs]
  · simp only [show (⟨min (k.val+1) m,by omega⟩ : Fin (m+1)) = l ↔ k.val+1 = l.val by
      rw [Fin.ext_iff]; dsimp; omega]

theorem site_orders (L : ℕ) :
    (List.ofFn ((1 : Equiv.Perm (Fin L)) : Fin L → Fin L)).reverse = Energy.chain L ∧
    (List.ofFn (Fin.revPerm (n:=L))).reverse = List.finRange L :=
  ⟨chain_one L,(reversed L).trans (List.ofFn_id _)⟩

theorem boundary_entry (z : ℂ) (t g : ℝ) (v : ℂ) :
    Limit.b z (Limit.ratio z t g) v = bEnd (Limit.s z) (Limit.c z) (t*Complex.I) g v := by
  rw [Limit.b_ratio,mul_comm]
  rfl

theorem boundary_product (s c : ℂ → ℂ) (η : ℂ) (b g : ℝ) (v : ℂ) :
    BEnd s c η b g v = bEnd s c η g v * bEnd s c η b v := mul_comm _ _

theorem periodic_weights (s c : ℂ → ℂ) (η : ℂ) (b g : ℝ) (L : ℕ) (i : ℤ)
    (m : ℕ) (w : ℂ) :
    paperMatrix true s c η b g L i m w =
      Complex.exp (-Complex.I*b)^(-i-(m:ℤ)) •
        ∑ k : Fin (m+1), Complex.exp (-Complex.I*b)^k.val •
          rowF s m η (u η i w) (1 : Equiv.Perm (Fin L)) k k := rfl

#print axioms local_up
#print axioms local_down
#print axioms site_orders
#print axioms boundary_entry
#print axioms boundary_product
#print axioms periodic_weights
end XXZ.AnnalsGibbs.TBA.IntegerGrid
end
