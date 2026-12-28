import AnnalsGibbs.PVIIITrace

/-! Lemma 5.1. The two extremal states form a diagonal two by two block
at index zero. Every other block has determinant G. Reindexing rows and
columns together preserves the determinant. -/
noncomputable section
namespace XXZ.AnnalsGibbs.BulkTrace
open Complex Matrix Finset Filter
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {M n : ℕ} {η v χ z : ℂ}

def prev (k : Fin (M+1)) : Fin (M+1) := ⟨if k.val=0 then M else k.val-1,by split <;> omega⟩

theorem prev_inj : Function.Injective (prev (M:=M)) := by
  intro k l h
  have e := congrArg Fin.val h
  simp only [prev] at e
  apply Fin.ext
  split_ifs at e <;> omega

def pairIndex (p : Fin 2 × Fin (M+1)) : Spin.State M :=
  if p.1=0 then (p.2,false) else (prev p.2,true)

theorem pair_inj : Function.Injective (pairIndex (M:=M)) := by
  rintro ⟨b,k⟩ ⟨c,l⟩ h
  fin_cases b <;> fin_cases c <;> simp [pairIndex] at h ⊢
  · exact h
  exact prev_inj h

def pairs (M : ℕ) : Fin 2 × Fin (M+1) ≃ Spin.State M :=
  Equiv.ofBijective pairIndex ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨pair_inj,by simp [Spin.State,mul_comm]⟩)

theorem opposite_pair (b : Fin 2) (k : Fin (M+1))
    (h : depth (pairIndex (b,k)) ≠ 0) :
    opposite (pairIndex (b,k)) = pairIndex (b.rev,k) := by
  fin_cases b <;> simp [pairIndex,prev,depth,opposite,Fin.rev,Fin.ext_iff,-Fin.val_eq_zero_iff] at h ⊢ <;>
    first | omega | split_ifs at * <;> omega

def pairBlock (η v : ℂ) (k : Fin (M+1)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun b c => L M η (v+η) (pairIndex (b,k)) (pairIndex (c,k))

theorem as_blocks (M : ℕ) (η v : ℂ) :
    (L M η (v+η)).submatrix (pairs M) (pairs M) =
      Matrix.blockDiagonal (pairBlock (M:=M) η v) := by
  ext ⟨b,k⟩ ⟨c,l⟩
  by_cases h : k=l
  · subst l
    rw [Matrix.blockDiagonal_apply_eq]
    rfl
  rw [Matrix.blockDiagonal_apply_ne _ _ _ h]
  change L M η (v+η) (pairIndex (b,k)) (pairIndex (c,l)) = 0
  have hp (a d : Fin 2) : pairIndex (a,k) ≠ pairIndex (d,l) :=
    fun e => h (congrArg Prod.snd (pair_inj e))
  rw [L,Matrix.of_apply,ite_eq_right (hp b c),mul_zero,zero_add]
  by_cases hd : depth (pairIndex (b,k)) = 0
  · rw [hd,p_zero,zero_mul]
  rw [opposite_pair _ _ hd,ite_eq_right (hp _ _),mul_zero]

theorem extreme (M : ℕ) (η v : ℂ) :
    (pairBlock (M:=M) η v 0).det = S η v (M+1)^2 := by
  rw [Matrix.det_fin_two]
  have h : S η (v+η) M = S η v (M+1) := by unfold S; congr 1; push_cast; ring
  simp [pairBlock,pairIndex,prev,L,depth,p_zero,sq,h]

theorem interior (η v : ℂ) (k : Fin M) :
    (pairBlock η v k.succ).det = scalar M η v := by
  have h₀ : depth (pairIndex (0,k.succ)) = k.val+1 := by simp [depth,pairIndex]
  have h₁ : depth (pairIndex (1,k.succ)) = M-k.val := by simp [depth,pairIndex,prev]
  have hp : opposite (pairIndex (0,k.succ)) = pairIndex (1,k.succ) :=
    opposite_pair _ _ (by rw [h₀]; omega)
  have hq : opposite (pairIndex (1,k.succ)) = pairIndex (0,k.succ) :=
    opposite_pair _ _ (by rw [h₁]; omega)
  have hn : pairIndex (0,k.succ) ≠ pairIndex (1,k.succ) := fun e => by
    have he := congrArg Prod.fst (pair_inj e)
    exact zero_ne_one he
  rw [Matrix.det_fin_two]
  simp only [pairBlock,Matrix.of_apply,L,h₀,h₁,hp,hq,hn,Ne.symm hn,ite_false,ite_true,
    mul_zero,mul_one,zero_add,add_zero,show M-(M-k.val)=k.val by omega]
  have he := determinant η (v+η) (show k.val+1 ≤ M by omega)
  rw [add_sub_cancel_right,show M+1-(k.val+1)=M-k.val by omega,
    show S η (v+η) M = S η v (M+1) by unfold S; congr 1; push_cast; ring] at he
  rw [Spin.scalar,show S η (v+η) k.val = sinh (v+(k.val+1:ℕ)*η) by unfold S;congr 1;push_cast;ring,
    mul_comm (S _ _ _),he]

theorem det_L (M : ℕ) (η v : ℂ) :
    (L M η (v+η)).det = S η v (M+1)^2 * scalar M η v ^ M := by
  rw [← Matrix.det_submatrix_equiv_self (pairs M),as_blocks,Matrix.det_blockDiagonal,
    Fin.prod_univ_succ,extreme]
  simp [interior]

theorem det_div (M : ℕ) (η v χ : ℂ) :
    (χ⁻¹ • L M η (v+η)).det =
      (S η v (M+1) / χ)^2 * (scalar M η v / χ^2)^M := by
  rw [Matrix.det_smul,det_L]
  simp only [Spin.State,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Nat.add_mul,one_mul,pow_add,div_eq_mul_inv,mul_pow,← inv_pow,← pow_mul]
  rw [Nat.mul_comm M 2]
  ring

#print axioms XXZ.AnnalsGibbs.BulkTrace.as_blocks
#print axioms XXZ.AnnalsGibbs.BulkTrace.interior
#print axioms XXZ.AnnalsGibbs.BulkTrace.det_L
#print axioms XXZ.AnnalsGibbs.BulkTrace.det_div
end XXZ.AnnalsGibbs.BulkTrace
end
