import ReadFusion
import XXZ.BetheTransferCommute

/-! Reading §5, cyclicity. Entries of the two products of L operators
act on the basis (j,i) of V_{s-2} ⊗ E. The free parameter t is r'. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends.Reading.Cyc
open Complex Step61.Site.Fusion Matrix Filter
open scoped Topology

variable (c : Resonance.Model)

abbrev State := c.Core × Fin c.s
abbrev Operator := Matrix (State c) (State c) ℂ

def left (e v t : ℂ) (x y : Bool) : Operator c :=
  Matrix.of fun o u => ∑ z : Bool,
    step c e (t+v+((c.s:ℂ)-1)*c.eta 0) x z o.2 u.2 *
    Spin.Pass.block (c.s-2) (c.eta 0) (t+c.eta 0) z y o.1 u.1

def right (e v t : ℂ) (x y : Bool) : Operator c :=
  Matrix.of fun o u => ∑ z : Bool,
    Spin.Pass.block (c.s-2) (c.eta 0) (t+c.eta 0) x z o.1 u.1 *
    step c e (t+v+((c.s:ℂ)-1)*c.eta 0) z y o.2 u.2

def gap (e v : ℂ) (j : c.Core) (i : Fin c.s) : ℂ :=
  v + (((c.s:ℂ)-2-i.val-j.val)*c.eta 0 + e/2)

def Regular (e v : ℂ) := ∀ j i, sinh (gap c e v j i) ≠ 0

theorem generic (e v : ℂ) : ∀ᶠ z in 𝓝[≠] v, Regular c e z := by
  unfold Regular
  exact eventually_all.mpr fun j => eventually_all.mpr fun i =>
    Bethe.sinh_add_eventually_ne v _

theorem small_raise (u : ℂ) (k j : c.Core) :
    Spin.Pass.block (c.s-2) (c.eta 0) u false true k j =
      if k.val = j.val+1 then c.midWeight j else 0 := by
  obtain ⟨k,hk⟩ := k
  obtain ⟨j,hj⟩ := j
  simp only [Spin.Pass.block,Spin.L,Matrix.of_apply,Spin.depth,Spin.opposite,
    Bool.false_eq_true,Prod.mk.injEq,Fin.mk.injEq,and_false,and_true,
    ite_false,mul_zero,zero_add,Resonance.Model.midWeight]
  by_cases h : k = 0
  · subst k
    simp [Spin.p_zero]
  simp only [show k-1 = j ↔ k = j+1 by omega]
  split <;> simp_all

theorem small_stay (u : ℂ) (k j : c.Core) :
    Spin.Pass.block (c.s-2) (c.eta 0) (u+c.eta 0) true true k j =
      if k = j then sinh (u+((j.val:ℂ)+1)*c.eta 0) else 0 := by
  by_cases h : k = j
  · subst k
    simp [Spin.Pass.block,Spin.L,Spin.depth,Spin.opposite,
      Spin.S]
    congr 1
    rw [Nat.cast_sub (by omega : j.val ≤ c.s-2)]
    ring
  simp [Spin.Pass.block,Spin.L,Spin.opposite,h]

theorem successors (e v t : ℂ) (j k : c.Core) (i l : Fin c.s) :
    left c e v t false true (k,l) (j,i) =
      (if k.val = j.val+1 ∧ l=i then
        c.midWeight j * sinh (t+v+((c.s:ℂ)-1)*c.eta 0+e/2-i.val*c.eta 0) else 0)
      + (if k=j ∧ l.val=i.val+1 then
        Spin.p (c.eta 0) (i.val+1) * sinh (t+((j.val:ℂ)+1)*c.eta 0) else 0) := by
  rw [left,Matrix.of_apply,Fintype.sum_bool,add_comm,small_raise,small_stay,
    Ends.a,Matrix.diagonal_apply,Ends.b]
  congr 1
  · by_cases hl : l=i
    · subst l
      simp [mul_comm]
    simp [hl]
  by_cases hi : l.val=i.val+1
  · simp [hi,Spin.p]
  simp [hi]

def ket (j : c.Core) (i : Fin c.s) : State c → ℂ := Pi.single (j,i) 1

/-- Choose r' to kill the successor in E. -/
theorem separate_left (e v : ℂ) {j k : c.Core} (h : k.val=j.val+1) (i : Fin c.s) :
    left c e v (-(((j.val:ℂ)+1)*c.eta 0)) false true *ᵥ ket c j i =
      (c.midWeight j * sinh (gap c e v j i)) • ket c k i := by
  rw [ket,Matrix.mulVec_single_one]
  funext ⟨u,l⟩
  rw [Matrix.col_apply,successors,neg_add_cancel,sinh_zero,mul_zero,ite_self,add_zero]
  rw [show -(((j.val:ℂ)+1)*c.eta 0)+v+((c.s:ℂ)-1)*c.eta 0+e/2-i.val*c.eta 0 =
    gap c e v j i by unfold gap; ring]
  simp [ket,Pi.single_apply,← h,Fin.ext_iff]

/-- The other translation kills the successor in V_{s-2}. -/
theorem separate_right (e v : ℂ) (j : c.Core) {i l : Fin c.s} (h : l.val=i.val+1) :
    left c e v (i.val*c.eta 0-e/2-((c.s:ℂ)-1)*c.eta 0-v) false true *ᵥ ket c j i =
      (Spin.p (c.eta 0) (i.val+1) * -sinh (gap c e v j i)) • ket c j l := by
  rw [ket,Matrix.mulVec_single_one]
  funext ⟨k,u⟩
  rw [Matrix.col_apply,successors,sub_add_cancel,sub_add_cancel,sub_add_cancel,
    sub_self,sinh_zero,mul_zero,ite_self,zero_add]
  rw [show i.val*c.eta 0-e/2-((c.s:ℂ)-1)*c.eta 0-v+((j.val:ℂ)+1)*c.eta 0 =
    -gap c e v j i by unfold gap; ring, sinh_neg]
  simp [ket,Pi.single_apply,← h,Fin.ext_iff]

#print axioms generic
#print axioms successors
#print axioms separate_left
#print axioms separate_right
end XXZ.StringsIX.Highest.Ends.Reading.Cyc
end
