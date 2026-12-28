import AnnalsGibbs.OVIIISplit
import AnnalsGibbs.OVIIIContract

noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Complex Finset Step61.Site.Fusion Step61.Site.Fusion.Spin
set_option maxHeartbeats 1600000
variable (e : Ends) {v : ℂ} {i M l : ℕ}

variable {I : Type} [DecidableEq I]

omit [DecidableEq I] in
theorem lift_diag (v : ℂ) (i M k : ℕ) (f : Aux I) :
    newD (e.dl v i M) (Spin.lift k f) =
      Spin.lift k (diagAux (e.inner v (i+M) 1) f) := by
  funext b l x
  cases b <;> by_cases h : l=k <;>
    simp [Spin.lift,load,newD,diagAux,slot,h,inner,dl,ap,am]

def oneOutput (v : ℂ) (i M : ℕ) (a : List I) (w : (I → Bool) → ℂ) (b s : Bool) :=
  e.act v (i+M) 1 a (slot b.toNat w) s.toNat

theorem addAct_basis (v : ℂ) (i M : ℕ) (a : List I) (w : (I → Bool) → ℂ) (b : Bool) (k : ℕ) :
    e.addAct v i M a (basis b k w) = load k (e.oneOutput v i M a w b) := by
  rw [addAct,← lift_basis,lift_pass,e.lift_diag,lift_pass]
  rfl

theorem marked_add (v : ℂ) (i M : ℕ) (a : List I) (w z : (I → Bool) → ℂ) (c : ℂ) (x : I → Bool) :
    e.marked v i M a (w+c • z) x =
      e.marked v i M a w x + c * e.marked v i M a z x := by
  simp only [marked,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  have he := (slotMap k (I:=I)).map_add w (c • z)
  rw [map_smul] at he
  change slot k (w+c • z) = slot k w + c • slot k z at he
  rw [he,act,pass_add,pass_smul,diag_add,diag_smul,pass_add,pass_smul]
  simp only [act,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem marked_one (v : ℂ) (i M : ℕ) (a : List I) (w : (I → Bool) → ℂ) :
    e.marked v (i+M) 1 a w =
      e.oneOutput v i M a w false false +
        e.dr v i M • e.oneOutput v i M a w true true := by
  funext x
  simp [marked,outer,dr,oneOutput,cm,cp,Finset.sum_range_succ,Nat.add_assoc]

theorem recover_product (v : ℂ) (i M : ℕ) (a : List I) (w : (I → Bool) → ℂ) (x : I → Bool) :
    e.fullSum v i M a w x =
      Spin.cross M e.η (e.u v i) * e.marked v i M a (e.marked v (i+M) 1 a w) x := by
  let W := e.oneOutput v i M a w
  have hf (k : ℕ) : e.entrySum v i M a w x false k = e.partAux v i M a (W false) x false k := by
    rw [entrySum,unfolded,e.addAct_basis]
    rfl
  have ht (k : ℕ) : e.entrySum v i M a w x true k =
      e.dr v i M * e.partAux v i M a (W true) x true k := by
    rw [entrySum,unfolded,e.addAct_basis]
    rfl
  rw [fullSum]
  simp only [hf,ht,← mul_sum,e.trace_fst,e.trace_snd]
  rw [e.marked_one,e.marked_add]
  unfold W
  ring

#print axioms lift_diag
#print axioms addAct_basis
#print axioms marked_one
#print axioms recover_product

end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end
