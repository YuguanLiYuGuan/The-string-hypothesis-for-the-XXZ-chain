import StringsIX.OpInitial
import StringsIX.OpBoundary

/-! Both traversals preserve the symmetric auxiliary subspace.
The quotient gives the shorter transfer matrix with a scalar
factor from each boundary.  The action uses the same local
intertwiners as OVIIIAction, OVIIIJoin and OVIIIOrder. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.SineEnds
open Complex Finset Step61.Site.Fusion Step61.Site.Fusion.Spin
set_option maxHeartbeats 1600000
variable (e : SineEnds) {v : ℂ} {i M l : ℕ}

variable {I : Type}

open Ends (newD newD_congr newD_slide newD_add)

def enter (v : ℂ) (i M : ℕ) (f : Space I) : Space I :=
  applyDiag (e.inner v i M) (bridge M e.η (2*e.u v i+M*e.η) (newD (e.dl v i M) f))

def exit0 (v : ℂ) (i M : ℕ) (f : Space I) : Space I := fun a l x =>
  if a then
    e.bb v i (M+1+(M-l)) * (e.outer v i M l * f true l x) -
      p e.η (M-l) * (e.outer v i M (l+1) * f false (l+1) x)
  else
    e.bb v i (M+1+l) * (e.outer v i M l * f false l x) -
      p e.η l * (e.outer v i M (l-1) * f true (l-1) x)

def leave (v : ℂ) (i M : ℕ) (f : Space I) := newD (e.dr v i M) (e.exit0 v i M f)

theorem enter_sym (hv : Real.sin (2*v.im) ≠ 0) (i : ℕ) (hl : l ≤ M) (f : Aux I) (a : Bool) (x : I → Bool) :
    e.enter v i M (inc f) a l x =
      e.bb v i (2*M) * inc (diagAux (e.inner v i (M+1)) f) a l x := by
  obtain ⟨hu,hd⟩ := e.left_top hv i hl
  unfold enter applyDiag diagAux
  cases a
  · rw [bridge_up _ _ _ hl]
    simp only [newD,inc,Bool.false_eq_true,ite_false,ite_true,Pi.smul_apply,smul_eq_mul,
      Bool.toNat_false,Bool.toNat_true,Nat.add_zero]
    unfold bb at *
    cases l with
    | zero =>
      rw [p_zero,zero_mul,add_zero]
      rw [p_zero,zero_mul,add_zero] at hu
      linear_combination f 0 x * hu
    | succ l =>
      rw [Nat.succ_sub_one]
      linear_combination f (l+1) x * hu
  rw [bridge_down]
  simp only [newD,inc,Bool.false_eq_true,ite_false,ite_true,Pi.smul_apply,smul_eq_mul,
    Bool.toNat_false,Bool.toNat_true,Nat.add_zero]
  unfold bb at *
  linear_combination f (l+1) x * hd

theorem leave_sym (hv : Real.sin (2*v.im) ≠ 0) (i : ℕ) (hl : l ≤ M) (f : Aux I) (a : Bool) (x : I → Bool) :
    e.leave v i M (inc f) a l x =
      e.bb v i (M+1) * inc (diagAux (e.outer v i (M+1)) f) a l x := by
  cases a <;> simp only [leave,exit0,newD,inc,diagAux,Bool.toNat_false,Bool.toNat_true,Nat.add_zero,
    Bool.false_eq_true,ite_false,ite_true,Pi.smul_apply,smul_eq_mul]
  · cases l with
    | zero => simp [outer,p_zero]
    | succ l =>
      rw [Nat.succ_sub_one]
      linear_combination f (l+1) x * e.right_top hv i hl
  linear_combination f (l+1) x * e.right_last hv i hl

theorem enter_quot (hv : Real.sin (2*v.im) ≠ 0) (i : ℕ) (hl : l ≤ M) (f : Space I) (x : I → Bool) :
    quot (e.enter v i (M+1) f) l x =
      e.lowL v i M * diagAux (e.inner v i M) (quot f) l x := by
  have ht := e.left_low hv i hl
  have he := (e.left_top hv i (show l ≤ M+1 by omega)).2.trans
    (e.left_top hv i (show l+1 ≤ M+1 by omega)).1.symm
  unfold quot enter applyDiag diagAux
  rw [bridge_down,bridge_up _ _ _ (by omega),Nat.add_sub_cancel]
  simp only [newD,Bool.false_eq_true,ite_false,ite_true,Pi.smul_apply,smul_eq_mul]
  unfold bb at he ht
  linear_combination (f true l x - f false (l+1) x) * ht + f false (l+1) x * he

theorem leave_quot (hv : Real.sin (2*v.im) ≠ 0) (i : ℕ) (hl : l ≤ M) (f : Space I) (x : I → Bool) :
    quot (e.leave v i (M+1) f) l x =
      e.lowR v i M * diagAux (e.outer v i M) (quot f) l x := by
  have he := (e.right_last hv i (show l ≤ M+1 by omega)).trans
    (e.right_top hv i (show l+1 ≤ M+1 by omega)).symm
  simp only [quot,leave,newD,exit0,diagAux,Bool.false_eq_true,ite_false,ite_true,
    Pi.smul_apply,smul_eq_mul,Nat.add_sub_cancel]
  linear_combination (f true l x - f false (l+1) x) * e.right_low hv i hl + f false (l+1) x * he

variable {f g : Space I}
theorem enter_congr (h : Eqv M f g) (v : ℂ) (i : ℕ) :
    Eqv M (e.enter v i M f) (e.enter v i M g) :=
  ((newD_congr h _).bridge _ _).diag _

theorem leave_congr (h : Eqv M f g) (v : ℂ) (i : ℕ) :
    Eqv M (e.leave v i M f) (e.leave v i M g) := by
  apply newD_congr
  intro a l hl x
  simp only [exit0,h _ l hl,h _ (l-1) (by omega)]
  rcases hl.eq_or_lt with eq|lt
  · simp [eq,p_zero]
  rw [h _ _ lt]

variable [DecidableEq I]

def combine (v : ℂ) (i M : ℕ) (a : List I) (f : Space I) :=
  e.leave v i M (jointPass M e.η (fun _ => e.u v i) a
    (e.enter v i M (jointPass M e.η (fun _ => e.u v i) a.reverse f)))

theorem combine_congr (h : Eqv M f g) (v : ℂ) (i : ℕ) (a : List I) :
    Eqv M (e.combine v i M a f) (e.combine v i M a g) :=
  e.leave_congr ((e.enter_congr (h.jointPass _ _ a.reverse) v i).jointPass _ _ a) v i

def twoBulks (v : ℂ) (i : ℕ) (a : List I) (k : ℕ) :=
  bulk e.η (fun _ => e.u v i) a k * bulk e.η (fun _ => e.u v i) a.reverse k

def big (v : ℂ) (i M : ℕ) (a : List I) :=
  e.bb v i (2*M) * e.bb v i (M+1) * e.twoBulks v i a M

def small (v : ℂ) (i M : ℕ) (a : List I) :=
  e.lowL v i M * e.lowR v i M * e.twoBulks v i a (M+2)

theorem combine_sym (hv : Real.sin (2*v.im) ≠ 0) (i M : ℕ) (a : List I) (f : Aux I) :
    Eqv M (e.combine v i M a (inc f))
      (inc (e.big v i M a • diagAux (e.outer v i (M+1))
        (e.act v i (M+1) a f))) := by
  let w : I → ℂ := fun _ => e.u v i
  let z := bulk e.η w a.reverse M • pass (M+1) e.η w a.reverse f
  let y := e.bb v i (2*M) • diagAux (e.inner v i (M+1)) z
  have hL : Eqv M (e.enter v i M (inc z)) (inc y) := fun t _ hl x => e.enter_sym hv i hl z t x
  have hh := (e.enter_congr (joint_sym M e.η w a.reverse f) v i).trans hL
  have he := e.leave_congr ((hh.jointPass e.η w a).trans (joint_sym M e.η w a y)) v i
  apply he.trans
  intro t j hj x
  rw [e.leave_sym hv i hj]
  simp only [y,z,act,diag_smul,pass_smul,big,twoBulks,inc,Pi.smul_apply,smul_eq_mul,w]
  ring

theorem combine_quot (hv : Real.sin (2*v.im) ≠ 0) (i M : ℕ) (a : List I) (f : Space I) :
    Agree M (quot (e.combine v i (M+1) a f))
      (e.small v i M a • diagAux (e.outer v i M) (e.act v i M a (quot f))) := by
  let w : I → ℂ := fun _ => e.u v i
  let z := jointPass (M+1) e.η w a.reverse f
  let y := e.enter v i (M+1) z
  let t := jointPass (M+1) e.η w a y
  have h₁ : Agree M (quot y) (e.lowL v i M • diagAux (e.inner v i M) (quot z)) :=
    fun _ hl x => e.enter_quot hv i hl z x
  have h₂ : Agree M (quot (e.combine v i (M+1) a f))
      (e.lowR v i M • diagAux (e.outer v i M) (quot t)) :=
    fun _ hl x => e.leave_quot hv i hl t x
  have h₃ := h₁.trans (((joint_quot M e.η w a.reverse f).diag _).smul _)
  have h₄ := (joint_quot M e.η w a y).trans ((h₃.pass e.η w a).smul _)
  apply (h₂.trans ((h₄.diag _).smul _)).trans
  intro j _ x
  simp only [act,diag_smul,pass_smul,small,twoBulks,Pi.smul_apply,smul_eq_mul,w]
  ring

def actMap (v : ℂ) (i M : ℕ) (a : List I) : Module.End ℂ (Aux I) where
  toFun := e.act v i M a
  map_add' := by intro f g; rw [act,pass_add,diag_add,pass_add]; rfl
  map_smul' := by intro c f; rw [act,pass_smul,diag_smul,pass_smul]; rfl

theorem act_congr (v : ℂ) (i M : ℕ) (a : List I) (f g : Aux I) (h : Agree M f g) :
    Agree M (e.act v i M a f) (e.act v i M a g) :=
  ((h.pass _ _ a.reverse).diag _).pass _ _ a

def oldAct (v : ℂ) (i M : ℕ) (a : List I) (f : Space I) : Space I :=
  fun b => e.act v i M a (f b)

def addAct (v : ℂ) (i M : ℕ) (a : List I) (f : Space I) :=
  freshPass e.η (fun _ => e.u v (i+M)) a
    (newD (e.dl v i M) (freshPass e.η (fun _ => e.u v (i+M)) a.reverse f))

def unfolded (v : ℂ) (i M : ℕ) (a : List I) (f : Space I) :=
  e.leave v i M (e.oldAct v i M a
    (bridge M e.η (2*e.u v i+M*e.η) (e.addAct v i M a f)))

theorem reorder_full (v : ℂ) (i M : ℕ) (a : List I) (ha : a.Nodup) (f : Space I) :
    Eqv M (e.combine v i M a f) (e.unfolded v i M a f) := by
  let r : I → ℂ := fun _ => e.u v i
  let w : I → ℂ := fun _ => e.u v (i+M)
  have hw (j : I) : w j = r j + M*e.η := by simp only [r,w,u,Nat.cast_add];ring
  have hd (j : I) : r j + w j = 2*e.u v i + M*e.η := by rw [hw j];unfold r;ring
  rw [combine,old_new M e.η r w hw _ ha,old_new M e.η r w hw a.reverse (by simpa using ha),
    enter,newD_slide,slide]
  have h := move_all M e.η (2*e.u v i+M*e.η) r w hd a ha
    (newD (e.dl v i M) (freshPass e.η w a.reverse f))
  exact e.leave_congr ((h.symm.diag (e.inner v i M)).pass e.η r a) v i

omit [DecidableEq I] in
theorem exit0_add (v : ℂ) (i M : ℕ) (f g : Space I) :
    e.exit0 v i M (f+g) = e.exit0 v i M f + e.exit0 v i M g := by
  funext b l x
  cases b <;> simp only [exit0,Pi.add_apply,Bool.false_eq_true,ite_false,ite_true] <;> ring

theorem unfolded_add (v : ℂ) (i M : ℕ) (a : List I) (f g : Space I) :
    e.unfolded v i M a (f+g) = e.unfolded v i M a f + e.unfolded v i M a g := by
  have h (f g : Space I) : e.oldAct v i M a (f+g) =
      e.oldAct v i M a f + e.oldAct v i M a g := by
    funext b
    exact (e.actMap _ _ _ _).map_add (f b) (g b)
  simp only [unfolded,addAct,leave,freshPass_add,newD_add,bridge_add,h,exit0_add]

#print axioms combine_sym
#print axioms combine_quot
#print axioms reorder_full
#print axioms unfolded_add
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.SineEnds
end

/-! Compute the same auxiliary trace in two orders.  The decomposition
gives a sum of the adjacent levels.  Taking the new spin trace first
recovers the original product.  Adapted from OVIIISplit,
OVIIIContract and OVIIIRecover. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.SineEnds
open Complex Finset Step61.Site.Fusion Step61.Site.Fusion.Spin
set_option maxHeartbeats 1600000
variable (e : SineEnds) {v : ℂ} {i M l : ℕ}

variable {I : Type} [DecidableEq I]

def entrySum (v : ℂ) (i M : ℕ) (a : List I) (w : (I → Bool) → ℂ)
    (x : I → Bool) (s : Bool) (k : ℕ) :=
  e.unfolded v i M a (basis s k w) s k x

def fullSum (v : ℂ) (i M : ℕ) (a : List I) (w : (I → Bool) → ℂ)
    (x : I → Bool) :=
  (∑ k ∈ range (M+1), e.entrySum v i M a w x false k) +
    ∑ k ∈ range (M+1), e.entrySum v i M a w x true k

theorem split_sum (hv : Real.sin (2*v.im) ≠ 0) (i M : ℕ) (a : List I) (ha : a.Nodup)
    (w : (I → Bool) → ℂ) (x : I → Bool) :
    e.fullSum v i (M+1) a w x =
      e.big v i (M+1) a * e.marked v i (M+2) a w x +
      e.small v i M a * e.marked v i M a w x := by
  let F := e.unfolded v i (M+1) a
  let G := e.combine v i (M+1) a
  let T (j k : ℕ) := e.outer v i j k * e.act v i j a (slot k w) k x
  let H k := e.big v i (M+1) a * T (M+2) k
  let D k := e.small v i M a * T M k
  let A := e.entrySum v i (M+1) a w x false
  let B := e.entrySum v i (M+1) a w x true
  have he (f : Space I) : Eqv (M+1) (F f) (G f) := (e.reorder_full v i _ a ha f).symm
  have ht (b : Bool) (l : ℕ) (hl : l ≤ M+1) :
      G (inc (slot (l+b.toNat) w)) b l x = H (l+b.toNat) :=
    e.combine_sym hv i _ a _ b l hl x
  have h0 : A 0 = H 0 := by
    have e := ht false 0 (by omega)
    rw [Bool.toNat_false,Nat.add_zero,inc_zero] at e
    exact (he (basis false 0 w) false 0 (by omega) x).trans e
  have hM : B (M+1) = H (M+2) := by
    have h := e.combine_congr (Eqv.basis_top (M+1) w) v i a
    exact ((he (basis true (M+1) w)).trans h true _ le_rfl x).trans (ht true _ le_rfl)
  have hv (k : ℕ) (hk : k ≤ M) : A (k+1) + B k = H (k+1) + D k := by
    have hs := (he (inc (slot (k+1) w)) false (k+1) (by omega) x).trans
      (ht false (k+1) (by omega))
    unfold F at hs
    rw [inc_succ,unfolded_add,Pi.add_apply,Pi.add_apply,Pi.add_apply] at hs
    have hu := e.combine_quot hv i M a (basis true k w) k hk x
    rw [quot_true] at hu
    change quot (G (basis true k w)) k x = D k at hu
    have hq : B k - F (basis true k w) false (k+1) x = D k := by
      rw [←hu,quot,←he _ true k (by omega),←he _ false (k+1) (by omega)]
      rfl
    change A (k+1) + F (basis true k w) false (k+1) x = H (k+1) at hs
    linear_combination hs + hq
  have hm := sum_congr (s₁:=range (M+1)) rfl (fun k hk => hv k (Nat.le_of_lt_succ (mem_range.mp hk)))
  simp only [sum_add_distrib] at hm
  unfold marked
  rw [mul_sum,mul_sum]
  change (∑ k ∈ range (M+2), A k) + ∑ k ∈ range (M+2), B k =
    (∑ k ∈ range (M+3), H k) + ∑ k ∈ range (M+1), D k
  rw [sum_range_succ' A,sum_range_succ B,sum_range_succ H,sum_range_succ' H,h0,hM]
  linear_combination hm

open Ends (newD)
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

#print axioms split_sum
#print axioms trace_fst
#print axioms trace_snd
#print axioms recover_product
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.SineEnds
end

/-! Restore the scalar normalization on each term of the trace identity.
For the open chain the two passes contribute the power 2L. The
denominators are nonzero independently of the spin sector, the level
and the two real fields. Adapted from FuseVIINormalize, OVIIIWeights,
OVIIIMatrix and FuseVIIProduct. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.SineEnds
open Complex Finset Step61.Site.Fusion Step61.Site.Fusion.Spin
set_option maxHeartbeats 1600000
variable (e : SineEnds) {v : ℂ} {i M l : ℕ}

def cross (v : ℂ) (i m : ℕ) := sinh (2*e.u v i + m*e.η)

theorem cross_even (v : ℂ) (i m : ℕ) :
    e.cross v i (m+m) = sinh (2*e.u v (i+m)) := by
  unfold cross u
  push_cast
  congr 1
  ring

theorem cross_odd (v : ℂ) (i m : ℕ) :
    e.cross v i (m+m+1) = sinh (2*e.u v (i+m)+e.η) := by
  unfold cross u
  push_cast
  congr 1
  ring

def endsProduct (v : ℂ) (i m : ℕ) :=
  e.b e.minus (e.u v (i+m)) * e.b e.plus (e.u v (i+m+1))

def boundaryFactor (v : ℂ) (i m : ℕ) :=
  e.r v i * (∏ l ∈ range m, e.endsProduct v i l) /
    ∏ l ∈ range (m+1), e.B (-e.u v (i+l))

theorem factor_eq (v : ℂ) (i m : ℕ) :
    e.prefactor v i m = e.boundaryFactor v i m * e.cross v i m := by
  unfold prefactor boundaryFactor endsProduct cross
  rw [div_mul_eq_mul_div,mul_right_comm]

theorem factor_succ (v : ℂ) (i m : ℕ) :
    e.boundaryFactor v i (m+1) =
    e.boundaryFactor v i m * e.endsProduct v i m / e.B (-e.u v (i+m+1)) := by
  unfold boundaryFactor
  rw [prod_range_succ,prod_range_succ _ (m+1),← Nat.add_assoc]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem two_pow (v : ℂ) (i L k : ℕ) :
    e.twoBulks v i (List.finRange L) k = sinh (e.u v (i+k)) ^ (2*L) := by
  have h : S e.η (e.u v i) k = sinh (e.u v (i+k)) := by
    simp only [S,u,Nat.cast_add,add_mul,add_assoc]
  simp [twoBulks,bulk,h,two_mul,pow_add]

theorem xval (v : ℂ) (i m : ℕ) :
    Spin.cross m e.η (e.u v i) =
      e.cross v i m * sinh (2*e.u v (i+m)+e.η) := by
  unfold Spin.cross
  rw [two_mul,← e.cross_odd]
  rfl

theorem nonzeroX (hv : Real.sin (2*v.im) ≠ 0) (i m : ℕ) : Spin.cross m e.η (e.u v i) ≠ 0 :=
  mul_ne_zero (e.nz hv i m).2.2.2.2 (e.nz hv i (2*m+1)).2.2.2.2

theorem coeff_big (hv : Real.sin (2*v.im) ≠ 0) (i m L : ℕ) :
    Spin.cross m e.η (e.u v i) * (e.lower L v (i+m) * e.prefactor v i (m+1)) =
      e.prefactor v i m * e.endsProduct v i m * e.big v i m (List.finRange L) := by
  rw [e.xval,lower,e.factor_eq,e.factor_succ,e.factor_eq,big,two_pow]
  have he : e.bb v i (2*m) = sinh (2*e.u v (i+m)) := by
    rw [two_mul];exact e.cross_even v i _
  rw [he]
  unfold bb Zhou.b cross
  field_simp [e.pivot_ne hv,e.reflected_ne hv]

theorem coeff_small (hv : Real.sin (2*v.im) ≠ 0) (i m L : ℕ) :
    Spin.cross (m+1) e.η (e.u v i) * (e.upper L v (i+m+1) * e.prefactor v i m) =
      e.prefactor v i (m+1) * e.endsProduct v i (m+1) * e.small v i m (List.finRange L) := by
  rw [e.xval,upper,e.factor_eq,e.factor_eq,e.factor_succ,small,lowL,lowR,two_pow]
  have he : e.bb v i (2*(m+2)) = sinh (2*e.u v (i+(m+2))) := by
    rw [two_mul];exact e.cross_even v i _
  rw [he]
  have hx (k : ℕ) : e.endsProduct v i k = e.ap v i k * e.cp v i (k+1) := rfl
  have hn : e.B (-e.u v (i+m+1)) = e.cm v i (m+1) * e.am v i (m+1) := rfl
  have hp : e.B (e.u v (i+m+1)) = e.cp v i (m+1) * e.ap v i (m+1) := rfl
  rw [hx,hx,hn,hp,← Nat.add_assoc i m 1,← Nat.add_assoc i (m+1) 1,← Nat.add_assoc i m 1]
  unfold bb Zhou.b cross
  field_simp [(e.nz hv i m).1,(e.nz hv i (m+2)).2.2.1,(e.nz hv i (m+1)).2.1,
    (e.nz hv i (m+1)).2.2.2.1,e.pivot_ne hv]

open Matrix

theorem right_matrix (hv : Real.sin (2*v.im) ≠ 0) (L i m : ℕ) :
    e.lower L v (i+m+1) • e.fused L v i (m+2) =
      e.fused L v i (m+1) * e.basic L (e.u v (i+m+1)) -
        e.upper L v (i+m+1) • e.fused L v i m := by
  apply Matrix.mulVec_injective
  funext w x
  rw [smul_mulVec,sub_mulVec,← mulVec_mulVec,smul_mulVec,
      e.basic_marked hv,mulVec_smul,e.fused_marked,e.fused_marked,e.fused_marked]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  let a := List.finRange L
  have h := (e.recover_product v i (m+1) a w x).symm.trans
    (e.split_sum hv i m a (List.nodup_finRange _) w x)
  apply mul_left_cancel₀ (e.nonzeroX hv i (m+1))
  have hs := e.coeff_small hv i m L
  rw [Nat.add_assoc i m 1] at hs ⊢
  rw [mul_sub,← mul_assoc (e.lower _ _ _) (e.prefactor _ _ _) _,
    ← mul_assoc _ (e.lower _ _ _ * _) _,e.coeff_big hv]
  unfold endsProduct at hs ⊢
  unfold a at h
  linear_combination -(e.prefactor v i (m+1) *
    (e.b e.minus (e.u v (i+(m+1))) * e.b e.plus (e.u v (i+(m+1)+1)))) * h +
    e.marked v i m (List.finRange L) w x * hs

theorem full_step (hv : Real.sin (2*v.im) ≠ 0) (L i m : ℕ) : e.Step L v i m :=
  e.step_of_right hv L i (e.right_matrix hv L i) m

theorem hierarchy (hv : Real.sin (2*v.im) ≠ 0) (L D : ℕ) : e.Hierarchy L D v :=
  fun i _ m _ => e.full_step hv L i m

variable {L : ℕ} {x : Reorder.State L} {τ : ℂ → ℂ}

theorem basic_eigen (hx : e.Eigen L x τ) (v : ℂ) : op (e.basic L v) x = τ v • x :=
  WithLp.ofLp_injective 2 (hx v)

theorem fused_eigen (hv : Real.sin (2*v.im) ≠ 0) (hx : e.Eigen L x τ) (i m : ℕ)
    (hi : e.Initial L v i) (hs : ∀ j, j+2 ≤ m → e.Step L v i j) :
    op (e.fused L v i m) x = e.spec L τ v i (m+1) • x := by
  unfold spec
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [hi.1,value_one]
    simp only [op,map_smul,map_one,smul_apply]
    rfl
  | one =>
    have hn := e.lower_ne hv L i
    apply smul_right_injective _ hn
    dsimp only
    rw [← smul_apply,show e.lower L v i • op (e.fused L v i 1) =
      e.edge L v i • op (e.basic L (e.u v i)) by simp only [op,← map_smul,hi.2],
      smul_apply,e.basic_eigen hx,value_step,value_one,value_zero,Nat.add_zero,Function.comp_apply,
      mul_zero,sub_zero,smul_smul,smul_smul,mul_div_cancel₀ _ hn,mul_comm]
  | more m ih ih' =>
    have hn := e.lower_ne hv L (i+m+1)
    have he := hs m le_rfl
    unfold Step at he
    have h : e.lower L v (i+m+1) • op (e.fused L v i (m+2)) =
        op (e.basic L (e.u v (i+m+1))) * op (e.fused L v i (m+1)) -
          e.upper L v (i+m+1) • op (e.fused L v i m) := by
      simp only [op,← map_smul,he,map_sub,map_mul]
    apply smul_right_injective _ hn
    dsimp only
    rw [value_step,← smul_apply,h,_root_.sub_apply,mul_apply_eq_comp,
      smul_apply,ih' (fun j hj => hs j (by omega)),ih (fun j hj => hs j (by omega)),
      map_smul,e.basic_eigen hx,smul_smul,smul_smul,← sub_smul,
      Function.comp_apply,← Nat.add_assoc,smul_smul,mul_div_cancel₀ _ hn,mul_comm]

theorem p_eigen (hv : Real.sin (2*v.im) ≠ 0) (hx : e.Eigen L x τ) (hs : e.Hierarchy L (M+2) v) :
    op (e.pMatrix L M v) x = e.P L (M+2) τ v • x := by
  have h₁ := e.fused_eigen hv hx 1 (M+1) (e.initial hv L 1)
    (fun j hj => hs 1 le_rfl j (by omega))
  have h₀ := e.fused_eigen hv hx 0 (M+1) (e.initial hv L 0)
    (fun j hj => hs 0 (by omega) j (by omega))
  rw [fused,e.u_succ,e.u_zero] at h₁
  rw [fused,e.u_zero] at h₀
  rw [P,mul_comm (e.spec L τ v 0 _)]
  exact Data.eigen (e.product (M+1) (M+1) (M+1) L v) h₁ h₀

theorem matrix_action (hv : Real.sin (2*v.im) ≠ 0) (hx : e.Eigen L x τ) :
    op (e.pMatrix L M v) x = e.P L (M+2) τ v • x :=
  e.p_eigen hv hx (e.hierarchy hv L (M+2))

#print axioms right_matrix
#print axioms full_step
#print axioms hierarchy
#print axioms fused_eigen
#print axioms matrix_action
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.SineEnds
end
