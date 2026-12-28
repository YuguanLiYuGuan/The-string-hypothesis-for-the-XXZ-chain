import ReadHighAction

/-! Both factorizations use equality of coefficients on the symmetric
subspace. Pull out the first spin of the extra-site product. This is the
last spin of the physical product, with argument w+nη. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends.Reading
open Complex Finset Step61.Site.Fusion
set_option maxHeartbeats 1400000
variable (c : Resonance.Model)

variable {n : ℕ}

theorem total_perm (x : Bool) (i : Fin (n+1)) :
    (basis (n+1-(total x i).val) (total x i).val).Perm (x :: basis (n-i.val) i.val) := by
  cases x
  · simp only [total,Bool.toNat_false,Nat.add_zero,show n+1-i.val=n-i.val+1 by omega,basis,
      List.replicate_succ,List.cons_append]
    exact List.Perm.refl _
  simp only [total,Bool.toNat_true,Nat.add_sub_add_right,basis,
    List.replicate_succ (n:=i.val)]
  exact List.perm_middle

theorem split_auxiliary (e v : ℂ) (f : Amps c (n+1)) :
    separate c (auxiliary c e v f) =
    firstR c e v (fun x => auxiliary c e (v+c.eta 0) (separate c f x)) := by
  funext x q i
  have hz : word c e false (basis (n-i.val) i.val) (v+c.eta 0) (n+1) = 0 := by
    apply absent
    simp [basis]; omega
  simp only [separate,firstR,auxiliary,R,Matrix.of_apply,entry,
    perm c e false (total_perm x i) v,word_cons,act,Bool.not_false,add_mul,
    Finset.sum_add_distrib,Fintype.sum_bool,Finset.mul_sum,Matrix.mul_assoc]
  rw [add_comm]
  congr 1
  · rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,ite_true,zero_mul,zero_add,Fin.val_succ,Nat.succ_ne_zero,ite_false,
      Nat.add_sub_cancel,Matrix.mul_assoc]
    rfl
  · rw [Fin.sum_univ_castSucc,Fin.val_last,hz,zero_mul,mul_zero,add_zero]
    rfl

theorem split_physical (w : ℂ) (f : Amps c (n+1)) :
    (fun x => physical c w (lastL c (w+n*c.eta 0) (separate c f) x)) =
    sinh (w+n*c.eta 0) • separate c (physical c w f) := by
  funext x q i
  apply Matrix.ext
  intro a b
  let G : Aux Unit := fun l y => f (y ()) (Spin.clip (n+1) l) a b
  have h := Spin.symmetric (c.eta 0) w () G x (show i.val ≤ n by omega) (fun _ => q)
  change gate n (c.eta 0) w () (Spin.fresh (c.eta 0) (w+n*c.eta 0) () (Spin.inc G) x)
    i.val (fun _ => q) = Spin.S (c.eta 0) w n *
      gate (n+1) (c.eta 0) w () G (total x i).val (fun _ => q) at h
  rw [Spin.collapse,Spin.collapse] at h
  have ht (y : Bool) (j : Fin (n+1)) :
      Spin.clip (n+1) (j.val+y.toNat) = total y j := Spin.clip_val (total y j)
  simp only [Spin.S,Spin.fresh,Spin.inc,G,Function.update_self,ht,Spin.clip_val] at h
  simp only [physical,separate,lastL,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hx : x = y
  · simp [mix,hx]
  simp [mix,hx,Ne.symm hx]

#print axioms split_auxiliary
#print axioms split_physical
end XXZ.StringsIX.Highest.Ends.Reading
end
