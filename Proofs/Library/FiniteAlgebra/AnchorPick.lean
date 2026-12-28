import XXZ.PhaseThreeAnchorRow

/-! Project to a complete occupation (all rows) before distinguishing
the endpoint signs. Only coordinates on the chosen shape are evaluated
in the final limit. -/
noncomputable section
open Finset
namespace XXZ.Step61.Fixed.Anchor.Readings
open Step33 Step37 Comparison
variable {n : ℕ} (A : Readings n)
local notation "I" => Word n
local notation "J" => Fin (2*n)

def ends (a : I) := univ.filter (fun j => (-1:ℂ) ∈ A.O a j)

theorem end_mem {a : I} {j : J} (h : j ∈ A.ends a) : (-1:ℂ) ∈ A.O a j :=
  (mem_filter.mp h).2

theorem end_even {a : I} {j : J} (h : j ∈ A.ends a) : evenRow j = true :=
  A.even _ _ (A.end_mem h)

theorem end_pos {a : I} {j : J} (h : j ∈ A.ends a) : 0 < A.m a j :=
  A.pos_of_mem (A.end_mem h)

theorem end_data {a : I} {j : J} (h : j ∈ A.ends a) :
    A.root a j ≠ 0 ∧ IsIntegral ℤ ((A.den a j:ℂ) / A.root a j) :=
  (A.row a j (A.end_pos h)).endpoint (A.end_mem h) (A.square _ _ (A.end_mem h))

def signedRow (a : I) (j : J) : I → ℂ :=
  ((A.den a j:ℂ) / A.root a j) • (fun b => A.root b j)

theorem signed_test {a : I} {j : J} (h : j ∈ A.ends a) :
    Test A.p (half A.toLabels j) (A.signedRow a j) :=
  Lift.mul (A.end_data h).2 (Lift.basic (A.signed j (A.end_even h)))

def panel (a : I) (S : Finset J) : I → ℂ :=
  (∏ j, A.pick a j (pad (A.m a) S j)) * ∏ j ∈ S, A.signedRow a j

theorem panel_test {a : I} {S : Finset J} (hS : S ⊆ A.ends a) :
    Test A.p (fun b => cost (A.m a) (A.m b) S) (A.panel a S) := by
  have ht := Test.all univ
    (u := fun j => pad (A.m a) S j • width A.toLabels j)
    (v := fun j => A.pick a j (pad (A.m a) S j))
    (fun j _ => A.pick_test a j _ (pad_ge (fun _ h => A.end_pos (hS h)) j))
  have hv := Test.all S (u := half A.toLabels) (v := A.signedRow a)
    (fun _ h => A.signed_test (hS h))
  unfold panel
  convert Test.product ht hv using 1
  funext b
  simp [cost,Pi.add_apply,Finset.sum_apply,width,half,nsmul_eq_mul]

def unsigned (a : I) : ℕ := ∏ j, A.den a j ^ (A.slots a j).card

theorem panel_eq {a b : I} (S : Finset J) (hm : A.m b = A.m a) (ho : A.O b = A.O a) :
    A.panel a S b = (A.unsigned a:ℂ) * ∏ j ∈ S, A.signedRow a j b := by
  have he (j : J) : A.pick a j (pad (A.m a) S j) b =
      (A.den a j:ℂ)^(A.slots a j).card :=
    A.pick_eq hm (congrFun ho j) (fun h => by simp [pad,h])
  simp only [panel,Pi.mul_apply,Finset.prod_apply,he,unsigned,Nat.cast_prod,Nat.cast_pow]

theorem panel_zero {a b : I} (S : Finset J) (hm : A.m b = A.m a) (ho : A.O b ≠ A.O a) :
    A.panel a S b = 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ho
  rw [panel,Pi.mul_apply,Finset.prod_apply,prod_eq_zero (mem_univ j) (A.pick_zero _ hm hj),zero_mul]

def base (b : I) : ℤ := -energy (A.m b)
def mask (a b : I) : Prop := A.m b = A.m a ∧ A.O b = A.O a

open scoped Classical in
theorem masked {a : I} {S : Finset J} (hS : S ⊆ A.ends a) :
    Test A.p A.base (fun b => if A.mask a b then
      (A.unsigned a:ℂ) * ∏ j ∈ S, A.signedRow a j b else 0) := by
  let k := cost (A.m a) (A.m a) S + energy (A.m a)
  let c (b : I) := cost (A.m a) (A.m b) S
  have hs (b : I) (hb : A.m b ≠ A.m a) : A.base b + k < c b := by
    have h := cost_strict (a := A.m a) (b := A.m b) (S := S)
      (fun _ h => A.end_pos (hS h)) (fun _ h => A.parity a _ (A.end_even (hS h)))
      (fun _ h => A.parity b _ (A.end_even (hS h)))
      ((A.total a).trans (A.total b).symm) hb
    unfold base k c
    omega
  have he (b : I) (hb : A.m b = A.m a) : A.base b + k = c b := by
    unfold base k c
    rw [hb]
    ring
  have hx := Test.truncate (A.panel_test hS) A.small (z := fun b => A.base b + k) (by
    intro b
    by_cases hm : A.m b = A.m a
    · exact (he b hm).le
    exact (hs b hm).le)
  have hy := Test.shift hx (-k)
  simp only [add_neg_cancel_right] at hy
  convert hy using 1
  funext b
  change _ = if A.base b + k = c b then A.panel a S b else 0
  by_cases hm : A.m b = A.m a
  · rw [ite_eq_left (he b hm)]
    by_cases ho : A.O b = A.O a
    · rw [ite_eq_left (show A.mask a b from ⟨hm,ho⟩),A.panel_eq S hm ho]
    simp [mask,ho,A.panel_zero S hm ho]
  simp [mask,hm,(hs b hm).ne]

end XXZ.Step61.Fixed.Anchor.Readings

