import XXZ.PhaseThreeAnchorData

/-! Read the occupation of a single row by evaluating the complementary
polynomial on the distinct occupied points. Multiplicities at -1 are
retained in O. Repeated tests of the same point are unnecessary. -/
noncomputable section
open Matrix Finset
namespace XXZ.Step61.Fixed.Anchor.Readings
open Step33 Step37 Comparison
variable {n : ℕ} (A : Readings n)
local notation "I" => Word n
local notation "J" => Fin (2*n)

def slots (a : I) (j : J) := (A.O a j).toFinset
def den (a : I) (j : J) := 2 * gridSize (A.m a) j ^ 2

theorem mem_slots {a : I} {j : J} {y : ℂ} (hy : y ∈ A.slots a j) : y ∈ A.O a j :=
  Multiset.mem_toFinset.mp hy

theorem pos_of_mem {a : I} {j : J} {y : ℂ} (hy : y ∈ A.O a j) : 0 < A.m a j := by
  rw [← A.card]
  exact Multiset.card_pos_iff_exists_mem.mpr ⟨y,hy⟩

theorem den_pos (a : I) (j : J) (h : 0 < A.m a j) : 0 < A.den a j :=
  Nat.mul_pos (by decide) (pow_pos (A.row a j h).pos _)

theorem slots_le (a : I) (j : J) : (A.slots a j).card ≤ A.m a j := by
  rw [← A.card]
  exact Multiset.toFinset_card_le _

theorem hole_eq {a b : I} {j : J} (hm : A.m b = A.m a)
    (ho : A.O b j = A.O a j) (hj : 0 < A.m a j) : A.B b j = A.B a j := by
  have hr := A.row a j hj
  have he := (A.row b j (by rwa [hm])).factor
  rw [hm,ho] at he
  exact mul_left_cancel₀ (left_ne_zero_of_mul hr.prod_ne) (he.symm.trans hr.factor)

def selected (a : I) (j : J) (y : ℂ) : I → ℂ :=
  ((A.den a j:ℂ) / (A.B a j).eval y) • A.point a j y

theorem selected_test (a : I) (j : J) (y : ℂ) (hy : y ∈ A.slots a j) :
    Test A.p (width A.toLabels j) (A.selected a j y) := by
  have hr := A.row a j (A.pos_of_mem (A.mem_slots hy))
  exact Lift.mul (hr.div_integral (A.mem_slots hy)) (A.point_test a j (hr.integral (A.mem_slots hy)))

def pick (a : I) (j : J) (r : ℕ) : I → ℂ :=
  (∏ y ∈ A.slots a j, A.selected a j y) * A.point a j 0 ^ (r - (A.slots a j).card)

theorem pick_test (a : I) (j : J) (r : ℕ) (hr : A.m a j ≤ r) :
    Test A.p (r • width A.toLabels j) (A.pick a j r) := by
  have hp := Test.all (A.slots a j) (u := fun _ => width A.toLabels j)
    (v := A.selected a j) (A.selected_test a j)
  have hz := Test.power (A.point_test a j isIntegral_zero) (r - (A.slots a j).card)
  have h := Test.product hp hz
  rw [sum_const, ← add_smul, Nat.add_sub_of_le ((A.slots_le a j).trans hr)] at h
  exact h

theorem pick_eq {a b : I} {j : J} {r : ℕ} (he : A.m b = A.m a)
    (ho : A.O b j = A.O a j) (hr : A.m a j = 0 → r = 0) :
    A.pick a j r b = (A.den a j:ℂ)^(A.slots a j).card := by
  unfold pick
  rw [Pi.mul_apply,Finset.prod_apply,Pi.pow_apply]
  by_cases hj : 0 < A.m a j
  · have hf (y : ℂ) (hy : y ∈ A.slots a j) : A.selected a j y b = A.den a j := by
      rw [selected,Pi.smul_apply,smul_eq_mul,A.point_eq a b j y he hj,A.hole_eq he ho hj]
      exact div_mul_cancel₀ _ ((A.row a j hj).nonzero y (A.mem_slots hy))
    have hbj : 0 < A.m b j := by rwa [he]
    rw [prod_congr rfl hf,prod_const,A.point_eq a b j 0 he hj,
      (A.row b j hbj).eval_zero_eq_one (A.const b j hbj),one_pow,mul_one]
  have he' : A.slots a j = ∅ := card_eq_zero.mp (by have := A.slots_le a j;omega)
  simp [he',hr (by omega)]

theorem pick_zero {a b : I} {j : J} (r : ℕ) (he : A.m b = A.m a)
    (ho : A.O b j ≠ A.O a j) : A.pick a j r b = 0 := by
  have hcard : (A.O a j).card = (A.O b j).card := by rw [A.card,A.card,he]
  have hj : 0 < A.m a j := by
    by_contra! hz
    have ha : A.O a j = 0 := Multiset.card_eq_zero.mp (by rw [A.card]; omega)
    have hb : A.O b j = 0 := Multiset.card_eq_zero.mp (by rw [← hcard,ha]; rfl)
    exact ho (hb.trans ha.symm)
  have hr := A.row a j hj
  have hr' := A.row b j (by rwa [he])
  rw [he] at hr'
  obtain ⟨y,hy,hz⟩ := hr.distinguish hr' hcard ho.symm
  rw [pick,Pi.mul_apply,Finset.prod_apply,prod_eq_zero (show y ∈ A.slots a j from Multiset.mem_toFinset.mpr hy),zero_mul]
  rw [selected,Pi.smul_apply,smul_eq_mul,A.point_eq a b j y he hj,hz,mul_zero]

end XXZ.Step61.Fixed.Anchor.Readings

