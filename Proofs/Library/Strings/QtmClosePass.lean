import StringsIX.QtmCloseLine
import StringsIX.QtmClosePair

/-! Compute the action of both gates in a pair on the scalar
vector, leaving every other coordinate and the trace spin free.
Only values on valid heights are needed for this computation. -/
noncomputable section
namespace XXZ.StringsIX.QtmClose
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset
open scoped Topology
set_option maxHeartbeats 480000
namespace Expansion
namespace Pair
variable {m j k : ℕ} {η : ℂ}

def act (m : ℕ) (η u : ℂ) (j : ℕ) (b : Bool) (f : ℕ → Bool → ℂ) :=
  if b then Spin.S η u j * f j true + Spin.p η (m-j) * f (j+1) false
  else Spin.S η u (m-j) * f j false + Spin.p η j * f (j-1) true

theorem congr (hj : j ≤ m) (η u : ℂ) (b : Bool) {f g : ℕ → Bool → ℂ}
    (h : ∀ i, i ≤ m → ∀ r, f i r = g i r) : act m η u j b f = act m η u j b g := by
  cases b
  · simp only [act,Bool.false_eq_true,ite_false,h j hj,h (j-1) (by omega)]
  by_cases he : j = m
  · subst j
    simp [act,h m le_rfl,Spin.p]
  simp only [act,ite_true,h j hj,h (j+1) (by omega)]

def both (m : ℕ) (η v : ℂ) (j k : ℕ) (b : Bool) (f : ℕ → ℕ → Bool → ℂ) :=
  act m η (v+η) j b (fun i r => act m η v k r (f i))

theorem both_congr (hj : j ≤ m) (hk : k ≤ m) (η v : ℂ) (b : Bool)
    {f g : ℕ → ℕ → Bool → ℂ} (h : ∀ i, i ≤ m → ∀ l, l ≤ m → ∀ r, f i l r = g i l r) :
    both m η v j k b f = both m η v j k b g :=
  congr hj η (v+η) b fun i hi r => congr hk η v r (h i hi)

theorem shift (η v : ℂ) (j : ℕ) : Spin.S η (v+η) j = Spin.S η v (j+1) := by
  rw [Spin.s_succ,Spin.S,add_right_comm]

theorem both_sing (h : Regular m η) (hj : j ≤ m) (hk : k ≤ m) (v : ℂ)
    (e : Bool → ℂ) (b : Bool) :
    both m η v j k b (fun i l r => sing m η i l * e r) =
      G m η v * (sing m η j k * e b) := by
  cases b
  · simp only [both,act,Bool.false_eq_true,ite_false,ite_true,shift]
    linear_combination e false * first h hj hk v + e true * upper h hj hk v
  simp only [both,act,Bool.false_eq_true,ite_false,ite_true,shift]
  linear_combination e true * last h hj hk v + e false * lower (j:=j) (k:=k) h v

end Pair

variable {J : Type} [DecidableEq J] (m : J → ℕ)

def put (x : Config m) (i : J) (j : ℕ) : Config m :=
  if h : j < m i + 1 then Function.update x i ⟨j,h⟩ else x

theorem put_self (x : Config m) (i : J) : put m x i (x i).val = x := by
  rw [put,dite_eq_left (x i).isLt]
  exact Function.update_eq_self _ _

theorem put_val (x : Config m) (i : J) (j : ℕ) (hj : j ≤ m i) :
    (put m x i j i).val = j := by
  simp only [put,dite_eq_left (Nat.lt_succ_of_le hj),Function.update_self]

theorem put_other (x : Config m) (i : J) (j : ℕ) {k : J} (hk : k ≠ i) :
    put m x i j k = x k := by
  unfold put
  split_ifs
  · rw [Function.update_of_ne hk]
  rfl

theorem gate_act (η u : ℂ) (i : J) (g : Joint m) (b : Bool) (x : Config m) :
    gateAt m η u i g b x =
      Pair.act (m i) η u (x i).val b (fun j r => g r (put m x i j)) := by
  have hs (j : ℕ) (hj : j ≤ m i) (v : Unit → Bool) :
      slice m i x g j v = g (v ()) (put m x i j) := by
    rw [slice,put,dite_eq_left (Nat.lt_succ_of_le hj),dite_eq_left (Nat.lt_succ_of_le hj)]
  have hi := Nat.le_of_lt_succ (x i).isLt
  cases b
  · by_cases hj : 0 < (x i).val
    · simp [gateAt,gate,Pair.act,Spin.S,Spin.p,hj,hs _ hi,hs ((x i).val-1) (by omega)]
    have he : Spin.p η (x i).val = 0 := by simp [Spin.p,show (x i).val=0 by omega]
    simp [gateAt,gate,Pair.act,Spin.S,hj,hs _ hi,he]
  by_cases hj : (x i).val < m i
  · simp [gateAt,gate,Pair.act,Spin.S,Spin.p,hj,hs _ hi,hs ((x i).val+1) hj]
  have he : Spin.p η (m i-(x i).val) = 0 := by simp [Spin.p,show m i-(x i).val=0 by omega]
  simp [gateAt,gate,Pair.act,Spin.S,hj,hs _ hi,he]

variable {n : ℕ} (d : Fin n → ℕ)

def tensor (η : ℂ) : Vector (multiplicity d) :=
  fun x => ∏ i, Pair.sing (d i) η (x (i,false)).val (x (i,true)).val

theorem tensor_one (η : ℂ) : tensor d η (distinguished d) = 1 := by
  unfold tensor
  apply Finset.prod_eq_one
  intro i _
  exact Pair.sing_zero (d i) η

def rest (η : ℂ) (i : Fin n) (x : Config (multiplicity d)) :=
  ∏ j ∈ univ.erase i, Pair.sing (d j) η (x (j,false)).val (x (j,true)).val

theorem tensor_factor (η : ℂ) (i : Fin n) (x : Config (multiplicity d)) :
    tensor d η x =
      Pair.sing (d i) η (x (i,false)).val (x (i,true)).val * rest d η i x :=
  (Finset.mul_prod_erase _ _ (mem_univ i)).symm

def changePair (x : Config (multiplicity d)) (i : Fin n) (j k : ℕ) :=
  put (multiplicity d) (put (multiplicity d) x (i,false) j) (i,true) k

theorem tensor_change (η : ℂ) (i : Fin n) (x : Config (multiplicity d))
    (j k : ℕ) (hj : j ≤ d i) (hk : k ≤ d i) :
    tensor d η (changePair d x i j k) = Pair.sing (d i) η j k * rest d η i x := by
  rw [tensor_factor d η i,changePair,put_other _ _ _ _ (show (i,false) ≠ (i,true) by simp),
    put_val (multiplicity d) x (i,false) j hj,put_val (multiplicity d) _ (i,true) k hk]
  apply congrArg (fun c : ℂ => Pair.sing (d i) η j k * c)
  apply Finset.prod_congr rfl
  intro p hp
  have he : p ≠ i := (mem_erase.mp hp).1
  simp only [put_other (k:=(p,false)) _ _ (i,true) _ (by simp [he]),
    put_other (k:=(p,true)) _ _ (i,true) _ (by simp [he]),
    put_other (k:=(p,false)) _ _ (i,false) _ (by simp [he]),
    put_other (k:=(p,true)) _ _ (i,false) _ (by simp [he])]

theorem pair_sing {η : ℂ} (i : Fin n) (h : Pair.Regular (d i) η)
    (v : ℂ) (e : Bool → ℂ) (b : Bool) (x : Config (multiplicity d)) :
    gateAt (multiplicity d) η (v+η) (i,false)
      (gateAt (multiplicity d) η v (i,true) (fun r y => e r * tensor d η y)) b x =
      Pair.G (d i) η v * (e b * tensor d η x) := by
  have hj : (x (i,false)).val ≤ d i := Nat.le_of_lt_succ (x (i,false)).isLt
  have hk : (x (i,true)).val ≤ d i := Nat.le_of_lt_succ (x (i,true)).isLt
  rw [gate_act]
  simp only [gate_act,put_other (k:=(i,true)) _ _ (i,false) _ (by simp)]
  let f := fun j k r => e r * tensor d η (changePair d x i j k)
  let A := fun r => e r * rest d η i x
  have he : ∀ j, j ≤ d i → ∀ k, k ≤ d i → ∀ r, f j k r = Pair.sing (d i) η j k * A r := by
    intro j hj k hk r
    unfold f A
    rw [tensor_change d η i x j k hj hk]
    ring
  change Pair.both (d i) η v (x (i,false)).val (x (i,true)).val b f = _
  rw [Pair.both_congr hj hk η v b he,Pair.both_sing h hj hk,tensor_factor d η i x]
  unfold A
  ring

end Expansion
#print axioms XXZ.StringsIX.QtmClose.Expansion.Pair.both_sing
#print axioms XXZ.StringsIX.QtmClose.Expansion.gate_act
#print axioms XXZ.StringsIX.QtmClose.Expansion.tensor_one
#print axioms XXZ.StringsIX.QtmClose.Expansion.tensor_change
#print axioms XXZ.StringsIX.QtmClose.Expansion.pair_sing
end XXZ.StringsIX.QtmClose
end
