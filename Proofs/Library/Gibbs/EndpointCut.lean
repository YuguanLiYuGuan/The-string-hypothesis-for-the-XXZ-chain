import AnnalsGibbs.NormScalarPass

/-! Lemma 3.1 at the upper endpoint. Use the word from Paper117B.Periodic
and the order and join from ProductCut. The cut acts on the quotient by
scalar matrices through NormScalarEntry.entry_action. In particular one
can split the word without inverting the change of basis in NormScalarPass.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.ScalarQuotient
open Matrix Finset
open Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic
set_option maxHeartbeats 800000

variable {m n d : ℕ}

/-- The first local map acts first on the input matrix. -/
theorem word_prod (m : ℕ) (η v : ℂ) (x y : Bits n) :
    word m η v x y =
      (List.ofFn (fun i => site m η v (x i) (y i))).reverse.prod := by
  induction n with
  | zero => simp [word]; rfl
  | succ n ih =>
    obtain ⟨a,x,rfl⟩ := Fin.exists_cons x
    obtain ⟨b,y,rfl⟩ := Fin.exists_cons y
    rw [word_cons,ih,List.ofFn_succ]
    simp
    rfl

theorem action_cut (m : ℕ) (η v : ℂ) (x y : Bits (n+d)) (G : EndSpace m) :
    action m η v x y G =
      action m η v (fun i : Fin d => x (i.natAdd n)) (fun i => y (i.natAdd n))
        (action m η v (fun i : Fin n => x (i.castAdd d)) (fun i => y (i.castAdd d)) G) := by
  unfold action
  rw [word_prod,word_prod,word_prod,List.ofFn_add,List.reverse_append,List.prod_append,
    pow_add,_root_.mul_inv_rev,← smul_smul,map_smul]
  rfl

theorem entry_cut (m : ℕ) (η v : ℂ) (r : Bool) (n d : ℕ) (i j : Coord m) :
    entry m η v (order r (n+d)) i j =
      ∑ k, join r (entry m η v (order r n) k j) (entry m η v (order r d) i k) := by
  ext x y
  have h := congrFun (entry_action m η v (order r d) (last r n d x) (last r n d y)
    (action m η v (words (order r n) (first r n d x)) (words (order r n) (first r n d y))
      (unit j))) i
  simp only [Matrix.sum_apply,join,entry,Matrix.of_apply,first,last,Equiv.apply_symm_apply]
  rw [action_cut (n:=n) (d:=d)]
  simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,entry,first,last,Equiv.apply_symm_apply] at h
  refine h.symm.trans ?_
  exact sum_congr rfl fun k _ => mul_comm _ _

def W (M : ℕ) (η v : ℂ) (r adj : Bool) (n : ℕ) (i j : Coord (M+1)) : Physical n :=
  let A := entry (M+1) η v (order r n) i j
  if adj then Aᴴ else A

theorem split (M : ℕ) (η v : ℂ) (r adj : Bool) (n d : ℕ) (i j : Coord (M+1)) :
    W M η v r adj (n+d) i j =
      ∑ k, join r (W M η v r adj n k j) (W M η v r adj d i k) := by
  have he := entry_cut (M+1) η v r n d i j
  cases adj
  · exact he
  simp only [W,ite_true,he,conjTranspose_sum,join_adjoint]

#print axioms word_prod
#print axioms action_cut
#print axioms entry_cut
#print axioms split
end XXZ.AnnalsGibbs.Product.ScalarQuotient
end
