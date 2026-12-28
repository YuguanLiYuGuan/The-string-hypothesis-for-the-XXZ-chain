import XXZ.PhaseFourSiteStripLine

/-! Section 3, Lemma 3.1. In the product L_B(w) L_A(v), B acts
last. The two auxiliary coordinates are stored in the order A,B.
The basis calculation adapts Spin.Exchange.raising_basis to unequal
spectral parameters.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Product
open Complex Finset Matrix
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Exchange
set_option maxHeartbeats 900000
variable {M i j : ℕ} {η v w d : ℂ}

def raisingBA (η w v : ℂ) (G : Pairs M M) := onB η w (onA η v (input G)) false

theorem raisingBA_apply (η w v : ℂ) (u z : Fin (M+1)) (q : Fin (M+1) × Fin (M+1)) :
    raisingBA η w v (Exchange.basis M z.val u.val) q =
      L M η w (q.2,false) (u,false) * L M η v (q.1,false) (z,true) +
      L M η w (q.2,false) (u,true) * L M η v (q.1,true) (z,true) := by
  have hg (b : Bool) (l : Fin (M+1)) :
      onA η v (input (Exchange.basis M z.val u.val)) b (q.1,l) =
        if l=u then L M η v (q.1,b) (z,true) else 0 := by
    simp only [onA,Fintype.sum_bool,input,ite_true,Bool.false_eq_true,ite_false,Pi.zero_apply,
      mul_zero,sum_const_zero,add_zero]
    by_cases e : l=u <;> simp [Exchange.basis,←Fin.ext_iff,e]
  rw [raisingBA,onB,Fintype.sum_bool]
  simp only [hg]
  simp [add_comm]

theorem raisingBA_basis (η w v : ℂ) (hi : i ≤ M) (hj : j ≤ M) :
    raisingBA η w v (Exchange.basis M j i) =
      (p η (j+1) * S η w (M-i)) • Exchange.basis M (j+1) i +
      (p η (i+1) * S η v j) • Exchange.basis M j (i+1) := by
  funext q
  have h₁ : L M η w (q.2,false) (⟨i,by omega⟩,false) =
      if q.2.val=i then S η w (M-i) else 0 := by
    by_cases e : q.2.val=i <;> simp [L,depth,opposite,Fin.ext_iff,e]
  have h₂ : L M η v (q.1,true) (⟨j,by omega⟩,true) =
      if q.1.val=j then S η v j else 0 := by
    by_cases e : q.1.val=j
    · simp [L,depth,opposite,Fin.ext_iff,e,show M-(M-j)=j by omega]
    simp [L,depth,opposite,Fin.ext_iff,e]
  rw [raisingBA_apply η w v ⟨i,by omega⟩ ⟨j,by omega⟩,h₁,h₂,rising,rising]
  simp only [Exchange.basis,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases e : q.2.val=i <;> by_cases e' : q.2.val=i+1 <;>
    by_cases f : q.1.val=j <;> by_cases f' : q.1.val=j+1 <;>
    simp [e,e',f,f',mul_comm]

#print axioms raisingBA
#print axioms raisingBA_apply
#print axioms raisingBA_basis
end XXZ.AnnalsGibbs.Product
end
