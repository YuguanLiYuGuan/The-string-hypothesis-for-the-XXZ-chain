import AnnalsGibbs.OVIIIEnds

noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Complex Finset Step61.Site.Fusion Step61.Site.Fusion.Spin
set_option maxHeartbeats 1600000
variable (e : Ends) {v : ℂ} {i M l : ℕ}

variable {I : Type}

def newD (d : ℂ) (f : Space I) : Space I := fun a => if a then d • f a else f a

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

theorem enter_sym (hv : v.re ≠ 0) (i : ℕ) (hl : l ≤ M) (f : Aux I) (a : Bool) (x : I → Bool) :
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

theorem leave_sym (hv : v.re ≠ 0) (i : ℕ) (hl : l ≤ M) (f : Aux I) (a : Bool) (x : I → Bool) :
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

theorem enter_quot (hv : v.re ≠ 0) (i : ℕ) (hl : l ≤ M) (f : Space I) (x : I → Bool) :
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

theorem leave_quot (hv : v.re ≠ 0) (i : ℕ) (hl : l ≤ M) (f : Space I) (x : I → Bool) :
    quot (e.leave v i (M+1) f) l x =
      e.lowR v i M * diagAux (e.outer v i M) (quot f) l x := by
  have he := (e.right_last hv i (show l ≤ M+1 by omega)).trans
    (e.right_top hv i (show l+1 ≤ M+1 by omega)).symm
  simp only [quot,leave,newD,exit0,diagAux,Bool.false_eq_true,ite_false,ite_true,
    Pi.smul_apply,smul_eq_mul,Nat.add_sub_cancel]
  linear_combination (f true l x - f false (l+1) x) * e.right_low hv i hl + f false (l+1) x * he

#print axioms enter_sym
#print axioms leave_sym
#print axioms enter_quot
#print axioms leave_quot

end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end
