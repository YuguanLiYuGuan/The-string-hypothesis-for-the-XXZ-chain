import StringsIX.OppIXCutIncrements
import StringsIX.ClusterIXTensor

/-! Summing translates by their first site. We use Cluster.pack_attach and
Cluster.cat_assoc so all changes of length are explicit. The two finite
summation rules are Fin.sum_univ_succ and Fin.sum_univ_castSucc from
leanprover-community/mathlib4, Algebra/BigOperators/Fin.lean (Apache 2.0,
fc4f59e577feb1a4956671bc04ac18aaaf8cd842). -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Product AnnalsGibbs.Gibbs.Centered
open AnnalsGibbs.Gibbs.Centered.Cluster
open Matrix Finset
set_option maxHeartbeats 540000

private theorem pack_inj {n : ℕ} {X Y : Physical n} (h : pack X = pack Y) : X = Y :=
  eq_of_heq (Sigma.mk.inj_iff.mp h).2

private theorem one_empty (x y : Fin 0 → Bool) :
    (1:Physical 0) x y = 1 := by
  rw [Subsingleton.elim x y,Matrix.one_apply_eq]

private theorem nil_left {n : ℕ} (X : Physical n) : cat (empty 0) (pack X) = pack X := by
  change pack (Product.join false (1:Physical 0) X) = _
  refine pack_ext (Nat.zero_add n) ?_
  intro x y
  simp only [Product.join,Matrix.of_apply,last_part,Bool.false_eq_true,
    ite_false,Nat.add_zero,one_empty,one_mul]

private theorem nil_right {n : ℕ} (X : Physical n) : cat (pack X) (empty 0) = pack X := by
  change pack (Product.join false X (1:Physical 0)) = _
  refine pack_ext (Nat.add_zero n) ?_
  intro x y
  simp only [Product.join,Matrix.of_apply,first_part,Bool.false_eq_true,
    ite_false,one_empty,mul_one]

private theorem pack_prepend {n : ℕ} (X : Physical n) :
    pack (prependId X) = cat (empty 1) (pack X) := by
  unfold prependId transport
  rw [pack_cast]
  rfl

variable (F : (k : ℕ) → Physical (k+1))

private theorem pack_translate (n k : ℕ) (i : Fin (n-k)) :
    pack (translates false F n k i) =
      cat (cat (empty i.val) (pack (F k))) (empty (n-(i.val+k+1))) :=
  pack_attach false i (F k)

theorem shift_translate (n k : ℕ) (i : Fin (n-k)) :
    translates false F (n+1) k ⟨i.val+1,by omega⟩ =
      prependId (translates false F n k i) := by
  apply pack_inj
  rw [pack_translate,pack_prepend,pack_translate,←cat_assoc,←cat_assoc,cat_empty]
  simp only [show n+1-(i.val+1+k+1)=n-(i.val+k+1) by omega,Nat.add_comm 1 i.val]

private theorem sum_fin_shift {α : Type} [AddCommMonoid α] {m p : ℕ} (e : m=p+1)
    (f : Fin m → α) : ∑ i, f i = f ⟨0,by omega⟩ + ∑ i : Fin p, f ⟨i.val+1,by omega⟩ := by
  subst m
  exact Fin.sum_univ_succ f

theorem atLength_succ (n : ℕ) (k : Fin (n+1)) :
    atLength F (n+1) k.val = firstF F n k + prependId (atLength F n k.val) := by
  unfold atLength
  rw [sum_fin_shift (show n+1-k.val=n-k.val+1 by omega),prependId_sum]
  exact congrArg (firstF F n k + ·) (sum_congr rfl fun i _ => shift_translate F n k.val i)

private def start (n : ℕ) (k : Fin (n+1)) (X : Physical (k.val+1)) : Physical (n+1) :=
  transport (show k.val+1+(n-k.val)=n+1 by omega) (Product.join false X (1:Physical (n-k.val)))

private theorem pack_start (n : ℕ) (k : Fin (n+1)) (X : Physical (k.val+1)) :
    pack (start n k X) = cat (pack X) (empty (n-k.val)) := by
  unfold start transport
  rw [pack_cast]
  rfl

private theorem firstF_eq (n : ℕ) (k : Fin (n+1)) :
    firstF F n k = start n k (F k.val) := by
  apply pack_inj
  rw [firstF,pack_translate,pack_start]
  change cat (cat (empty 0) (pack (F k.val))) (empty (n+1-(0+k.val+1))) = _
  rw [nil_left,show n+1-(0+k.val+1)=n-k.val by omega]

private theorem start_sub (n : ℕ) (k : Fin (n+1)) (X Y : Physical (k.val+1)) :
    start n k (X-Y) = start n k X - start n k Y := by
  have h {m a : ℕ} (e : m=a) (A B : Physical m) :
      transport e (A-B) = transport e A - transport e B := by subst a; rfl
  unfold start
  rw [←h]
  congr 1
  ext i j
  simp only [Product.join,Matrix.of_apply,Matrix.sub_apply,sub_mul]

private theorem start_extend (n : ℕ) (k : Fin n) (X : Physical (k.val+1)) :
    start n k.succ (Product.join false X (1:Physical 1)) = start n k.castSucc X := by
  apply pack_inj
  rw [pack_start,pack_start]
  change cat (cat (pack X) (empty 1)) (empty (n-(k.val+1))) = cat (pack X) (empty (n-k.val))
  rw [cat_assoc,cat_empty,show 1+(n-(k.val+1))=n-k.val by omega]

theorem firstF_last (n : ℕ) : firstF F n (Fin.last n) = F n := by
  apply pack_inj
  rw [firstF_eq,pack_start,Fin.val_last,Nat.sub_self,nil_right]

theorem firstF_diff (n : ℕ) (k : Fin n) :
    firstF (diffF F) n k.succ = firstF F n k.succ - firstF F n k.castSucc := by
  rw [firstF_eq,firstF_eq,firstF_eq]
  change start n k.succ (F (k.val+1) - Product.join false (F k.val) (1:Physical 1)) =
    start n k.succ (F (k.val+1)) - start n k.castSucc (F k.val)
  rw [start_sub,start_extend]

/-- At the first site the differences telescope, leaving the term of full length. -/
theorem sum_firstF (n : ℕ) : ∑ k, firstF (diffF F) n k = F n := by
  have h := (Fin.sum_univ_succ (firstF F n)).symm.trans (Fin.sum_univ_castSucc (firstF F n))
  rw [firstF_last] at h
  rw [Fin.sum_univ_succ]
  simp only [firstF_diff,Finset.sum_sub_distrib]
  rw [show firstF (diffF F) n 0 = firstF F n 0 from rfl,←add_sub_assoc,h,add_sub_cancel_left]

/-- Adding one site on the left shifts every old translate and contributes
the total of the increments starting at that new site. -/
theorem fullF_succ (n : ℕ) :
    fullF F (n+1) = transport (show 1+n=n+1 by omega)
      (Product.join false (1:Physical 1) (fullF F n)) + F n := by
  change (∑ k : Fin (n+1), atLength (diffF F) (n+1) k.val) = prependId (fullF F n) + F n
  rw [Finset.sum_congr rfl (fun (k : Fin (n+1)) _ => atLength_succ (diffF F) n k),
    Finset.sum_add_distrib,sum_firstF,←prependId_sum,add_comm (F n),Fin.sum_univ_castSucc,
    Fin.val_last,atLength_self,add_zero]
  rfl

#print axioms XXZ.StringsIX.Resonance.Opp.shift_translate
#print axioms XXZ.StringsIX.Resonance.Opp.atLength_succ
#print axioms XXZ.StringsIX.Resonance.Opp.firstF_last
#print axioms XXZ.StringsIX.Resonance.Opp.firstF_diff
#print axioms XXZ.StringsIX.Resonance.Opp.sum_firstF
#print axioms XXZ.StringsIX.Resonance.Opp.fullF_succ
end XXZ.StringsIX.Resonance.Opp
end
