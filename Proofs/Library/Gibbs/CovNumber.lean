import AnnalsGibbs.BondSplit

/-! The total spin in the z direction is n/2 minus the number of down
spins. Working in the spin basis makes its commutator a difference of
two real weights. Fin.sum_univ_add and Equiv.sum_comp are from mathlib4
v4.36.0 (Apache 2.0). -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1100000

variable {n d : ℕ}

def spinZ (a : Bool) : ℝ := if a then -(1/2) else 1/2

def spinSum (x : Bits n) : ℝ := ∑ i, spinZ (x i)

def totalSz (n : ℕ) : Physical n := diagonal fun x => (spinSum x : ℂ)

theorem E_support {i : Fin n} {a b : Bool} {x y : Bits n}
    (h : E n i.val a b x y ≠ 0) :
    a = x i ∧ b = y i ∧ ∀ j, j ≠ i → x j = y j := by
  have hh (j : Fin n) :
      (if j.val = i.val then (Matrix.single a b 1 : Two) else 1) (x j) (y j) ≠ 0 :=
    fun h0 => h (prod_eq_zero (mem_univ j) h0)
  have hi := hh i
  rw [ite_eq_left rfl, Matrix.single_apply] at hi
  have hxy : a = x i ∧ b = y i := by
    by_contra hn
    exact hi (ite_eq_right hn)
  refine ⟨hxy.1,hxy.2,fun j hj => ?_⟩
  have hj' := hh j
  rw [ite_eq_right (show j.val ≠ i.val from fun he => hj (Fin.ext he))] at hj'
  exact of_not_not fun he => hj' (Matrix.one_apply_ne he)

theorem E_diagonal (i : Fin n) (a : Bool) (x y : Bits n) :
    E n i.val a a x y = if x = y ∧ a = x i then 1 else 0 := by
  split
  next h =>
    obtain ⟨rfl,rfl⟩ := h
    simp only [E,tensor,Matrix.of_apply]
    apply prod_eq_one
    intro j _
    by_cases hj : j = i
    · subst j; simp
    · simp [show j.val ≠ i.val from fun he => hj (Fin.ext he)]
  next h =>
    by_contra hn
    obtain ⟨hx, hy, he⟩ := E_support hn
    exact h ⟨funext fun j => by
      by_cases hj : j = i
      · subst j; exact hx.symm.trans hy
      · exact he j hj, hx⟩

theorem totalSz_eq (n : ℕ) : totalSz n = ∑ i ∈ range n, Sz n i := by
  rw [← Fin.sum_univ_eq_sum_range (Sz n)]
  ext x y
  rw [totalSz,diagonal_apply,Matrix.sum_apply]
  by_cases h : x = y
  · subst y
    rw [ite_eq_left rfl,spinSum,Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Sz,Matrix.smul_apply, Matrix.sub_apply, E_diagonal, E_diagonal]
    cases x i <;> norm_num [spinZ,Complex.real_smul]
  · rw [ite_eq_right h]
    simp [Sz,E_diagonal,h]

theorem totalSz_selfAdjoint (n : ℕ) : IsSelfAdjoint (totalSz n) := by
  simp only [IsSelfAdjoint,totalSz_eq,star_sum,Sz_star]

theorem charge_of_entries {U : Physical n} {a : ℝ}
    (h : ∀ x y, U x y ≠ 0 → spinSum x - spinSum y = a) :
    totalSz n * U - U * totalSz n = (a:ℂ) • U := by
  ext x y
  rw [totalSz,Matrix.sub_apply,diagonal_mul,mul_diagonal,Matrix.smul_apply,
    smul_eq_mul,mul_comm (U x y),← sub_mul,← Complex.ofReal_sub]
  by_cases he : U x y = 0
  · simp [he]
  · rw [h _ _ he]

theorem E_charge (i : Fin n) (a b : Bool) :
    totalSz n * E n i.val a b - E n i.val a b * totalSz n =
      ((spinZ a - spinZ b : ℝ):ℂ) • E n i.val a b := by
  apply charge_of_entries
  intro x y h
  obtain ⟨hx, hy, he⟩ := E_support h
  unfold spinSum
  rw [← sum_sub_distrib, sum_eq_single i, hx, hy]
  · intro j _ hj; rw [he j hj, sub_self]
  · simp

theorem spinSum_join (o : Bool) (x : Bits (n+d)) :
    spinSum x = spinSum (first o n d x) + spinSum (last o n d x) := by
  unfold spinSum
  rw [← Equiv.sum_comp (order o n) (fun i => spinZ (first o n d x i)),
      ← Equiv.sum_comp (order o d) (fun i => spinZ (last o n d x i)),
      ← Equiv.sum_comp (order o (n+d)) (fun i => spinZ (x i)), Fin.sum_univ_add]
  simp [first,last,words]

theorem spinSum_count (x : Bits n) : spinSum x = (n:ℝ)/2 - Bethe.numberDown x := by
  have he (i : Fin n) : spinZ (x i) = (1:ℝ)/2 - ((if x i then 1 else 0 : ℕ):ℝ) := by
    cases x i <;> norm_num [spinZ]
  simp only [spinSum,he,sum_sub_distrib,Bethe.numberDown,Nat.cast_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

#print axioms spinSum_count
#print axioms E_support
#print axioms E_diagonal
#print axioms totalSz_eq
#print axioms totalSz_selfAdjoint
#print axioms charge_of_entries
#print axioms E_charge
#print axioms spinSum_join
end XXZ.AnnalsGibbs.Gibbs.Bond
end
