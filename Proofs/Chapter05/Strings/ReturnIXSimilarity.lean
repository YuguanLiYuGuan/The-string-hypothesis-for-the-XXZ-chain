import StringsIX.ReturnIXOperator
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! The interior heights 1,…,s-1 carry the lower L operator
after a diagonal change of basis. Intertwining requires only
the orbit relation. Coprimality is used to invert the change
of basis. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Complex Filter Matrix
open scoped Topology
set_option maxHeartbeats 470000
variable (c : Model)
open XXZ.StringsIX.Returns

abbrev Core := Fin (c.s-2+1)
def enter (i : c.Core) : c.Height := ⟨i.val+1,by have hs := c.two_le; omega⟩
def midWeight (i : c.Core) := Spin.p (c.eta 0) (i.val+1)

theorem enter_eq {i j : c.Core} : c.enter i = c.enter j ↔ i = j := by
  simp only [enter,Fin.mk.injEq,Nat.add_right_cancel_iff,Fin.val_inj]

theorem core_lt (i : c.Core) : i.val+1 < c.s := by
  have hs := c.two_le
  omega

theorem p_mirror (k : ℕ) (h : k ≤ c.s) :
    Spin.p (c.eta 0) (c.s-k) = c.phase * (-Spin.p (c.eta 0) k) := by
  rw [Spin.p,Spin.p,Nat.cast_sub h,sub_mul,c.orbit,sub_eq_neg_add,Ends.sinh_period,sinh_neg]
  rfl

private theorem diag_entry {m : ℕ} (η v : ℂ) (a : Bool) (i j : Fin (m+1)) :
    block m η v a a i j =
      if i = j then Spin.S η v (if a then i.val else m-i.val) else 0 := by
  cases a <;> by_cases he : i = j <;>
    simp [block,Spin.L,Spin.depth,Spin.opposite,he,
      show m-(m-j.val) = j.val by omega]

private theorem lower_entry {m : ℕ} (η v : ℂ) (i j : Fin (m+1)) :
    block m η v false true i j =
      if i.val = j.val+1 then Spin.p η i.val else 0 := by
  obtain ⟨k,hk⟩ := i
  obtain ⟨l,hl⟩ := j
  simp only [block,Spin.L,Matrix.of_apply,Spin.depth,Spin.opposite,Bool.false_eq_true,
    Prod.mk.injEq,Fin.mk.injEq,and_false,and_true,ite_false,mul_zero,zero_add]
  by_cases h : k = 0
  · subst k; simp [Spin.p_zero]
  simp only [show k-1 = l ↔ k = l+1 by omega]
  split <;> simp

private theorem upper_entry {m : ℕ} (η v : ℂ) (i j : Fin (m+1)) :
    block m η v true false i j =
      if i.val+1 = j.val then Spin.p η (m-i.val) else 0 := by
  obtain ⟨k,hk⟩ := i
  obtain ⟨l,hl⟩ := j
  simp only [block,Spin.L,Matrix.of_apply,Spin.depth,Spin.opposite,Bool.true_eq_false,
    Prod.mk.injEq,Fin.mk.injEq,and_false,and_true,ite_false,ite_true,mul_zero,zero_add]
  by_cases h : k = m
  · subst k; simp [Spin.p_zero]
  rw [min_eq_left (by omega : k+1 ≤ m)]
  split <;> simp

theorem diag_core (v : ℂ) (a : Bool) (i j : c.Core) :
    block c.s (c.eta 0) v a a (c.enter i) (c.enter j) * c.midWeight j =
      c.midWeight i * block (c.s-2) (c.eta 0) (v+c.eta 0) a a i j := by
  have hs := c.two_le
  have hu : (if a then (c.enter i).val else c.s-(c.enter i).val) =
      (if a then i.val else c.s-2-i.val)+1 := by
    cases a <;> simp [enter] <;> omega
  have hv (k : ℕ) : Spin.S (c.eta 0) v (k+1) = Spin.S (c.eta 0) (v+c.eta 0) k := by
    rw [Spin.s_succ,Spin.S]
    congr 1
    ring
  simp only [diag_entry,hu,c.enter_eq,hv]
  by_cases h : i = j
  · subst j
    simp only [ite_true]
    exact mul_comm _ _
  simp [h]

theorem block_core (v : ℂ) (x y : Bool) (i j : c.Core) :
    block c.s (c.eta 0) v x y (c.enter i) (c.enter j) * c.midWeight j =
      c.midWeight i * block (c.s-2) (c.eta 0) (v+c.eta 0) x y i j := by
  cases x <;> cases y
  · exact c.diag_core v false i j
  · simp only [lower_entry,show (c.enter i).val = (c.enter j).val+1 ↔
        i.val = j.val+1 by simp [enter]]
    by_cases h : i.val = j.val+1
    · simp only [ite_eq_left h]
      simp only [midWeight,enter,← h]
    simp [h]
  · simp only [upper_entry,show (c.enter i).val+1 = (c.enter j).val ↔
        i.val+1 = j.val by simp [enter]]
    by_cases h : i.val+1 = j.val
    · have hi := c.core_lt i
      have hj := c.core_lt j
      simp only [ite_eq_left h,show c.s-2-i.val = c.s-(j.val+1) by omega,
        show (c.enter i).val = i.val+1 from rfl,c.p_mirror _ hi.le,c.p_mirror _ hj.le,
        midWeight]
      ring
    simp [h]
  exact c.diag_core v true i j

def midBlock (xy : Letter) := (c.localBlock xy 0).submatrix c.enter c.enter
def smallBlock (xy : Letter) :=
  (sinh (c.w/2))⁻¹ • block (c.s-2) (c.eta 0) (c.w/2+c.eta 0) xy.1 xy.2

theorem mid_intertwine (xy : Letter) :
    c.midBlock xy * Matrix.diagonal c.midWeight = Matrix.diagonal c.midWeight * c.smallBlock xy := by
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,midBlock,Matrix.submatrix_apply,localBlock,
    smallBlock,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,scale_zero,sub_zero,
    mul_assoc,c.block_core]
  ring

theorem word_intertwine (w : List Letter) :
    run c.midBlock w * Matrix.diagonal c.midWeight =
      Matrix.diagonal c.midWeight * run c.smallBlock w := by
  induction w with
  | nil => simp [run_nil]
  | cons x w ih =>
    rw [run_cons,run_cons,Matrix.mul_assoc,ih,← Matrix.mul_assoc,c.mid_intertwine,Matrix.mul_assoc]

theorem midWeight_ne (hp : c.p.Coprime c.s) (i : c.Core) : c.midWeight i ≠ 0 := by
  have hs : (c.s:ℂ) ≠ 0 := by exact_mod_cast c.hs.ne'
  have ha : 2*c.eta 0 = 2*(Real.pi:ℂ)*I*(c.p/c.s) := by
    rw [← mul_div_assoc]
    apply (eq_div_iff hs).mpr
    linear_combination 2*c.orbit
  have hr : IsPrimitiveRoot (exp (2*c.eta 0)) c.s := by
    rw [ha]; exact isPrimitiveRoot_exp_of_coprime c.p c.s c.hs.ne' hp
  intro hz
  apply hr.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero i.val) (c.core_lt i)
  rw [midWeight,Spin.p,Complex.sinh] at hz
  have he := sub_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right two_ne_zero)
  rw [← Complex.exp_nat_mul,show ((i.val+1:ℕ):ℂ)*(2*c.eta 0) =
    ((i.val+1:ℕ):ℂ)*c.eta 0 + ((i.val+1:ℕ):ℂ)*c.eta 0 by ring,Complex.exp_add]
  nth_rw 1 [he]
  rw [← Complex.exp_add,neg_add_cancel,Complex.exp_zero]

theorem interior_similarity (hp : c.p.Coprime c.s) (w : List Letter) (i j : c.Core) :
    run c.midBlock w i j =
      (c.midWeight i * run c.smallBlock w i j) / c.midWeight j := by
  have h := congrArg (fun A => A i j) (c.word_intertwine w)
  change (run c.midBlock w * Matrix.diagonal c.midWeight) i j =
    (Matrix.diagonal c.midWeight * run c.smallBlock w) i j at h
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul] at h
  exact (eq_div_iff (c.midWeight_ne hp j)).mpr h

#print axioms XXZ.StringsIX.Resonance.Model.block_core
#print axioms XXZ.StringsIX.Resonance.Model.mid_intertwine
#print axioms XXZ.StringsIX.Resonance.Model.word_intertwine
#print axioms XXZ.StringsIX.Resonance.Model.midWeight_ne
#print axioms XXZ.StringsIX.Resonance.Model.interior_similarity
end XXZ.StringsIX.Resonance.Model
end
