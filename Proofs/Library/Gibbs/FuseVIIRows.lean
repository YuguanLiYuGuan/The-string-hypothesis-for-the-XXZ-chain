import AnnalsGibbs.FuseVIIEdges

/-! Comparison of the ordered products in the fusion estimates with
the spin coordinates of the algebraic Bethe ansatz. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion
open Matrix hiding row
open Finset Complex Q.Generic Q.Generic.ABA Step33.WallCount
open Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass Step61.Site.Fusion.Spin.Exchange
set_option maxHeartbeats 1300000
variable {n : ℕ}

theorem site_one (η v : ℂ) (a b c d : Bool) :
    L 1 η v (finTwoEquiv.symm a,b) (finTwoEquiv.symm c,d) = R η v a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [L,depth,opposite,finTwoEquiv,Prod.ext_iff,Step61.Site.Fusion.Spin.S,p,R]

theorem put_bits (i : Fin n) (s : Word n) (y : Bool) :
    Function.update (bits n s) i y = bits n (put i y s) := by
  funext j
  by_cases h : j = i
  · subst j
    cases y <;> simp [put,bits]
  cases y <;> simp [put,bits,h]

theorem ordered_one (η v : ℂ) (l : List (Fin n)) (a b : Bool) (s t : Word n) :
    ordered (fun _ => L 1 η v) l (finTwoEquiv.symm a,bits n s)
      (finTwoEquiv.symm b,bits n t) = T l η 0 v a b s t := by
  induction l generalizing s a with
  | nil =>
    rw [ordered,T_nil,Matrix.one_apply,Matrix.one_apply]
    by_cases h : a = b <;> simp [h,Prod.ext_iff,Matrix.one_apply]
  | cons i l ih =>
    rw [ordered,T_cons,Pi.zero_apply,sub_zero,Matrix.mul_apply (M:=S i η v),Matrix.sum_apply]
    let w := fun p => ordered (fun _ => L 1 η v) l p (finTwoEquiv.symm b,bits n t)
    change (atBit i (L 1 η v) *ᵥ w) (finTwoEquiv.symm a,bits n s) = _
    rw [atBit_apply,mulVec,dotProduct,Fintype.sum_prod_type,← Equiv.sum_comp finTwoEquiv.symm]
    refine Finset.sum_congr rfl fun c _ => ?_
    change _ = (S i η v a c *ᵥ fun r => T l η 0 v c b r t) s
    rw [site_act]
    simp only [w,put_bits,site_one,ih]
    rfl

theorem row_one (η v : ℂ) (σ : Equiv.Perm (Fin n)) (a b : Bool) :
    row 1 η v σ (finTwoEquiv.symm a) (finTwoEquiv.symm b) =
      spinMatrix (T (List.ofFn σ).reverse η 0 v a b) := by
  ext x y
  obtain ⟨s,rfl⟩ := (bits n).surjective x
  obtain ⟨t,rfl⟩ := (bits n).surjective y
  rw [spinMatrix_apply]
  exact ordered_one η v _ _ _ _ _

theorem ordered_zero (η v : ℂ) (l : List (Fin n)) (x y : Pass.Bits n) :
    ordered (fun _ => L 0 η v) l (0,x) (0,y) = sinh v ^ l.length * (1 : Product.Physical n) x y := by
  induction l with
  | nil => simp [ordered,Matrix.one_apply,Prod.ext_iff]
  | cons i l ih =>
    rw [ordered]
    let w := fun p => ordered (fun _ => L 0 η v) l p (0,y)
    change (atBit i (L 0 η v) *ᵥ w) (0,x) = _
    rw [atBit_apply,Step61.Site.Fusion.Spin.L_apply]
    have hd : depth (M:=0) (0,x i) = 0 := Nat.eq_zero_of_le_zero (depth_le _)
    simp only [hd,Step61.Site.Fusion.Spin.p_zero,Function.update_eq_self,w,ih,List.length_cons,
      Step61.Site.Fusion.Spin.S,tsub_zero,Nat.cast_zero,zero_mul,add_zero,pow_succ]
    ring

theorem row_zero (η v : ℂ) (σ : Equiv.Perm (Fin n)) :
    row 0 η v σ 0 0 = sinh v ^ n • (1 : Product.Physical n) := by
  ext x y
  have h := ordered_zero η v (List.ofFn σ).reverse x y
  rw [List.length_reverse,List.length_ofFn] at h
  exact h

#print axioms ordered_zero
#print axioms row_zero
#print axioms ordered_one
#print axioms row_one
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion
end
