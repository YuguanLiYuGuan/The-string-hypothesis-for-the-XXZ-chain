import AnnalsGibbs.OVIIIOrder

noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Complex Finset Step61.Site.Fusion Step61.Site.Fusion.Spin
set_option maxHeartbeats 1600000
variable (e : Ends) {v : ℂ} {i M l : ℕ}

variable {I : Type} [DecidableEq I]

def partAux (v : ℂ) (i M : ℕ) (a : List I) (w : Bool → ((I → Bool) → ℂ))
    (x : I → Bool) (s : Bool) (k : ℕ) :=
  e.exit0 v i M (e.oldAct v i M a (Spin.X M e.η (e.u v i) w k)) s k x

theorem trace_fst (v : ℂ) (i M : ℕ) (a : List I)
    (w : Bool → ((I → Bool) → ℂ)) (x : I → Bool) :
    ∑ k ∈ range (M+1), e.partAux v i M a w x false k =
      Spin.cross M e.η (e.u v i) * e.marked v i M a (w false) x := by
  let η := e.η
  let u := e.u v i
  let T := e.actMap v i M a
  let D := e.outer v i M
  let F k := Zhou.b η u (M+1+k) * (D k * T (Spin.X M η u w k false) k x)
  let G k := p η k * (D (k-1) * T (Spin.X M η u w k true) (k-1) x)
  have hG : G (M+1) = 0 := by
    have he : T (Spin.X M η u w (M+1) true) M x = T 0 M x :=
      e.act_congr v i M a _ _ (X_outside η u w M) M le_rfl x
    simp [G,he]
  have h0 : G 0 = 0 := by simp [G,p_zero]
  have hs : ∑ k ∈ range (M+1), G k = ∑ k ∈ range (M+1), G (k+1) := by
    have hh := (sum_range_succ G (M+1)).symm.trans (sum_range_succ' G (M+1))
    simpa only [h0,hG,add_zero] using hh
  change (∑ k ∈ range (M+1), (F k - G k)) = _
  rw [sum_sub_distrib,hs,←sum_sub_distrib,marked,mul_sum]
  refine sum_congr rfl ?_
  intro k hk
  have hl := Nat.le_of_lt_succ (mem_range.mp hk)
  have hh := congrArg T (X_first η u w hl)
  rw [map_sub,map_smul,map_smul,map_smul] at hh
  have he := congrFun (congrFun hh k) x
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at he
  change F k - G (k+1) = Spin.cross M η u * (D k * T (slot k (w false)) k x)
  unfold F G
  rw [Nat.add_sub_cancel]
  linear_combination D k * he

theorem trace_snd (v : ℂ) (i M : ℕ) (a : List I)
    (w : Bool → ((I → Bool) → ℂ)) (x : I → Bool) :
    ∑ k ∈ range (M+1), e.partAux v i M a w x true k =
      Spin.cross M e.η (e.u v i) * e.marked v i M a (w true) x := by
  let η := e.η
  let u := e.u v i
  let T := e.actMap v i M a
  let D := e.outer v i M
  let F k := Zhou.b η u (M+1+(M-k)) * (D k * T (Spin.X M η u w k true) k x)
  let G k := p η (M-k) * (D (k+1) * T (Spin.X M η u w k false) (k+1) x)
  let V k := D k * T (slot k (w true)) k x
  have hm : G M = 0 := by simp [G,p_zero]
  have h0 : F 0 = Spin.cross M η u * V 0 := by
    unfold F V Spin.cross
    rw [Nat.sub_zero,X_zero,map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
      show M+1+M=2*M+1 by omega]
    ring
  change (∑ k ∈ range (M+1), (F k - G k)) = Spin.cross M η u * ∑ k ∈ range (M+1), V k
  rw [sum_sub_distrib,sum_range_succ' F M,sum_range_succ G M,sum_range_succ' V M,hm,h0]
  have hs : ∑ k ∈ range M, (F (k+1) - G k) = Spin.cross M η u * ∑ k ∈ range M, V (k+1) := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro k hk
    have hl := mem_range.mp hk
    have hh := congrArg T (X_second η u w hl.le)
    rw [map_sub,map_smul,map_smul,map_smul] at hh
    have he := congrFun (congrFun hh (k+1)) x
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at he
    unfold F G V
    rw [show M+1+(M-(k+1))=2*M-k by omega]
    linear_combination D (k+1) * he
  rw [sum_sub_distrib] at hs
  linear_combination hs

#print axioms trace_fst
#print axioms trace_snd

end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end
