import AnnalsGibbs.NormScalar

/-! For the pack map only the interior quantum integers are needed.
Adapt the weight recursion and the proof of L_dual from the project's
XXZ.PhaseFourSiteStripProjection, then use the product induction from
Paper117B.Periodic.combined_pack under these weaker hypotheses. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.ScalarQuotient
open Matrix Complex
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic
set_option maxHeartbeats 850000

variable {M k l n : ℕ} {η : ℂ}

def Interior (M : ℕ) (η : ℂ) := ∀ j, 0 < j → j ≤ M → p η j ≠ 0

theorem wt_ne_interior (hp : Interior M η) (hk : k≤M) : wt M η k ≠ 0 := by
  induction k with
  | zero => exact one_ne_zero
  | succ k ih =>
    rw [wt]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (ih (by omega)))
      (hp _ (by omega) (by omega))) (hp _ (by omega) (by omega))

theorem wt_succ_interior (hp : Interior M η) (hk : k<M) :
    p η (M-k) * wt M η (k+1) = -wt M η k * p η (k+1) := by
  rw [wt,mul_div_cancel₀ _ (hp _ (by omega) (by omega))]

theorem wt_up_interior (hp : Interior M η) (hk : k≤M) (hl : l≤M) :
    wt M η (M-l) * (if k-1=l then p η k else 0) =
      -wt M η (M-k) * (if M-l-1=M-k then p η (M-l) else 0) := by
  by_cases h : k=l+1
  · rw [ite_eq_left (by omega),ite_eq_left (by omega),show M-l=M-k+1 by omega]
    have hh := wt_succ_interior hp (show M-k<M by omega)
    rw [show M-(M-k)=k by omega] at hh
    linear_combination hh
  by_cases h₁ : k=0
  · by_cases h₂ : M=l
    · simp [h₁,h₂,p_zero]
    rw [ite_eq_right (by omega : M-l-1≠M-k),h₁]
    simp [p_zero]
  by_cases h₂ : M=l
  · rw [ite_eq_right (by omega : k-1≠l),h₂]
    simp [p_zero]
  rw [ite_eq_right (by omega : k-1≠l),ite_eq_right (by omega : M-l-1≠M-k)]
  ring

theorem wt_down_interior (hp : Interior M η) (hk : k≤M) (hl : l≤M) :
    wt M η (M-l) * (if min (k+1) M=l then p η (M-k) else 0) =
      -wt M η (M-k) * (if min (M-l+1) M=M-k then p η (M-(M-l)) else 0) := by
  by_cases h : l=k+1
  · rw [ite_eq_left (by omega),ite_eq_left (by omega),show M-(M-l)=l by omega,
      show M-k=M-l+1 by omega]
    have hh := wt_succ_interior hp (show M-l<M by omega)
    rw [show M-(M-l)=l by omega] at hh
    linear_combination hh
  have h₁ : (if min (k+1) M=l then p η (M-k) else 0) = 0 := by
    split
    · rw [show M-k=0 by omega,p_zero]
    rfl
  have h₂ : (if min (M-l+1) M=M-k then p η (M-(M-l)) else 0) = 0 := by
    split
    · rw [show M-(M-l)=0 by omega,p_zero]
    rfl
  rw [h₁,h₂,mul_zero,mul_zero]

theorem L_dual_interior (hp : Interior M η) (v : ℂ) (i j : Fin (M+1)) (a b : Bool) :
    wt M η j.rev.val * L M η v (i,a) (j,b) =
      -wt M η i.rev.val * L M η (-v-M*η) (j.rev,a) (i.rev,b) := by
  obtain ⟨k,hk⟩ := i
  obtain ⟨l,hl⟩ := j
  have he (r : ℕ) (hr : r≤M) : S η (-v-M*η) (M-r) = -S η v r := by
    rw [S,S,Nat.cast_sub hr,←sinh_neg]
    congr 1
    ring
  have h₁ : S η (-v-M*η) k = -S η v (M-k) := by
    simpa [show M-(M-k)=k by omega] using he (M-k) (by omega)
  have h₂ := he k (by omega)
  cases a <;> cases b <;>
    simp [L,depth,opposite,Fin.ext_iff]
  · by_cases h : k=l
    · subst l
      simp [h₁,show M-(M-k)=k by omega]
    simp [h,show M-l≠M-k by omega]
  · simpa using wt_up_interior (k:=k) (l:=l) hp (by omega) (by omega)
  · simpa using wt_down_interior (k:=k) (l:=l) hp (by omega) (by omega)
  by_cases h : k=l
  · subst l
    simp [h₂,show M-(M-k)=k by omega]
  simp [h,show M-l≠M-k by omega]

theorem dual_action_interior (hp : Interior M η) (v : ℂ) (G : EndSpace M) (a b : Bool) :
    coupled M M η v (pack M η G) a b = pack M η (localAction η v G a b) := by
  funext q
  obtain ⟨i,j⟩ := q
  change (∑ c : Bool, ∑ k : Fin (M+1), L M η (v+η) (i,a) (k,c) *
    ∑ l : Fin (M+1), L M η v (j,c) (l,b) * (G k l.rev * wt M η l.rev.val)) =
      localAction η v G a b i j.rev * wt M η j.rev.val
  rw [localAction_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc,Finset.sum_mul]
  apply congrArg (L M η (v+η) (i,a) (k,c) * ·)
  refine Fintype.sum_equiv (Fin.revPerm (n:=M+1)) _ _ fun l => ?_
  change _ = G k l.rev * -L M η (-v-M*η) (l.rev,c) (j.rev,b) * wt M η j.rev.val
  linear_combination G k l.rev * L_dual_interior hp v j l c b

theorem combined_pack_interior (hp : Interior M η) (v : ℂ) (x y : Bits n) (A : EndSpace M) :
    combined M M η v x y *ᵥ pack M η A = pack M η (word M η v x y A) := by
  induction n generalizing A with
  | zero => rw [combined_zero,Matrix.one_mulVec,word,LinearMap.id_apply]
  | succ n ih =>
    obtain ⟨a,x,rfl⟩ := Fin.exists_cons x
    obtain ⟨b,y,rfl⟩ := Fin.exists_cons y
    rw [combined_step,dual_action_interior hp,ih,word_cons]
    rfl

#print axioms wt_ne_interior
#print axioms wt_succ_interior
#print axioms wt_up_interior
#print axioms wt_down_interior
#print axioms L_dual_interior
#print axioms dual_action_interior
#print axioms combined_pack_interior
end XXZ.AnnalsGibbs.Product.ScalarQuotient
end
