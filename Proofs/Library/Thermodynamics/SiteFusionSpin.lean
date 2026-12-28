import XXZ.PhaseFourSiteFusionZhou

/-! Step60_literature §4.1 (4), Step65_station §1.1 and Zhou,
Appendix B. Separate one more auxiliary spin. The symmetric
subspace is described by equal coefficients, and the quotient by
their differences. All formulas are valid without dividing by a
quantum integer. -/
noncomputable section
open Complex Function
namespace XXZ.Step61.Site.Fusion.Spin
open Bethe

variable {I : Type} [DecidableEq I] {M l : ℕ} {η v : ℂ}

abbrev Space (I : Type) := Bool → Aux I

def inc (f : Aux I) : Space I := fun b l => f (l+b.toNat)
def quot (f : Space I) : Aux I := fun l x => f true l x - f false (l+1) x

def old (M : ℕ) (η v : ℂ) (i : I) (f : Space I) : Space I :=
  fun b => gate M η v i (f b)

def fresh (η v : ℂ) (i : I) (f : Space I) : Space I := fun b l x =>
  if x i = b then sinh (v+η)*f b l x else
    sinh v * f b l x + sinh η * f (x i) l (update x i b)

def joint (M : ℕ) (η v : ℂ) (i : I) (f : Space I) :=
  old M η v i (fresh η (v+M*η) i f)

def S (η v : ℂ) (k : ℕ) := sinh (v+k*η)
def p (η : ℂ) (k : ℕ) := sinh (k*η)

theorem s_succ (η v : ℂ) (k : ℕ) : S η v (k+1) = sinh (v+k*η+η) := by
  unfold S
  congr 1
  push_cast
  ring

theorem difference (x y t : ℂ) :
    sinh x*sinh (y+t) - sinh (x+t)*sinh y = sinh (x-y)*sinh t := by
  rw [sinh_add,sinh_add,sinh_sub]
  ring

theorem diag (η v : ℂ) (hl : l ≤ M) :
    S η v l * S η v (M+1) + p η (M-l) * sinh η = S η v (l+1)*S η v M := by
  have hh := difference (v+M*η) (v+l*η) η
  rw [show v+M*η-(v+l*η)=((M-l:ℕ):ℂ)*η by rw [Nat.cast_sub hl]; ring] at hh
  rw [s_succ,s_succ]
  unfold S p
  linear_combination -hh

theorem off (η v : ℂ) (hl : l ≤ M) :
    S η v (M-l) * sinh η + p η l * S η v (M+1) = p η (l+1) * S η v M := by
  have hh := difference (v+M*η) (l*η) η
  rw [show v+M*η-l*η=v+((M-l:ℕ):ℂ)*η by rw [Nat.cast_sub hl]; ring] at hh
  rw [s_succ]
  unfold S p
  push_cast
  rw [add_mul,one_mul]
  linear_combination -hh

theorem p_zero (η : ℂ) : p η 0 = 0 := by simp [p]

theorem gate_up (η v : ℂ) (i : I) (f : Aux I) (hl : l ≤ M) {x : I → Bool}
    (hx : x i = false) : gate M η v i f l x =
    S η v (M-l)*f l x + p η l * f (l-1) (update x i true) := by
  cases l <;> simp [gate,S,p,hx]

theorem gate_down (η v : ℂ) (i : I) (f : Aux I) (hl : l ≤ M) {x : I → Bool}
    (hx : x i = true) : gate M η v i f l x =
    S η v l*f l x + p η (M-l) * f (l+1) (update x i false) := by
  rcases hl.eq_or_lt with e|e
  · subst l
    simp [gate,S,p,hx]
  simp [gate,S,p,hx,e]

theorem fresh_eq (η v : ℂ) (M : ℕ) (i : I) (f : Space I) (b : Bool) (l : ℕ)
    (x : I → Bool) :
    fresh η (v+M*η) i f b l x =
      if x i = b then S η v (M+1) * f b l x else
        S η v M * f b l x + sinh η * f (x i) l (update x i b) := by
  rw [fresh,s_succ,S]

theorem symmetric (η v : ℂ) (i : I) (f : Aux I) (b : Bool) (hl : l ≤ M) (x : I → Bool) :
    joint M η v i (inc f) b l x = S η v M * inc (gate (M+1) η v i f) b l x := by
  have hu : M-l ≤ M := by omega
  have he : M-(M-l) = l := by omega
  have hd := diag η v hu
  have hf := off η v hu
  rw [he] at hd hf
  unfold joint old
  cases b <;> cases hx : x i
  · rw [gate_up _ _ _ _ hl hx]
    change _ = _ * gate (M+1) η v i f l x
    rw [gate_up _ _ _ _ (by omega) hx]
    simp only [fresh_eq,inc,hx,update_self,update_idem,(update_eq_self_iff (f:=x) (a:=i)).mpr hx.symm,
      Bool.true_eq_false,ite_true,ite_false,Bool.toNat_false,
      Bool.toNat_true,Nat.add_zero,show M+1-l=M-l+1 by omega]
    cases l with
    | zero => simp [p_zero]
    | succ l =>
      simp only [Nat.add_sub_cancel]
      linear_combination f (l+1) x * hd
  · rw [gate_down _ _ _ _ hl hx]
    change _ = _ * gate (M+1) η v i f l x
    rw [gate_down _ _ _ _ (by omega) hx]
    simp only [fresh_eq,inc,hx,update_self,Bool.true_eq_false,ite_true,ite_false,
      Bool.toNat_false,Bool.toNat_true,Nat.add_zero,show M+1-l=M-l+1 by omega]
    linear_combination f (l+1) (update x i false) * hf
  · rw [gate_up _ _ _ _ hl hx]
    change _ = _ * gate (M+1) η v i f (l+1) x
    rw [gate_up _ _ _ _ (by omega) hx]
    simp only [fresh_eq,inc,hx,update_self,Bool.false_eq_true,ite_true,ite_false,
      Bool.toNat_false,Bool.toNat_true,Nat.add_zero,Nat.add_sub_cancel,Nat.add_sub_add_right]
    cases l with
    | zero => simp [p]
    | succ l =>
      simp only [Nat.add_sub_cancel]
      linear_combination f (l+1) (update x i true) * off η v hl
  · rw [gate_down _ _ _ _ hl hx]
    change _ = _ * gate (M+1) η v i f (l+1) x
    rw [gate_down _ _ _ _ (by omega) hx]
    simp only [fresh_eq,inc,hx,update_self,update_idem,(update_eq_self_iff (f:=x) (a:=i)).mpr hx.symm,
      Bool.false_eq_true,ite_true,ite_false,Bool.toNat_false,Bool.toNat_true,Nat.add_zero,
      Nat.add_sub_add_right]
    linear_combination f (l+1) x * diag η v hl

theorem quotient (η v : ℂ) (i : I) (f : Space I) (hl : l < M) (x : I → Bool) :
    quot (joint M η v i f) l x = S η v (M+1) * gate (M-1) η v i (quot f) l x := by
  have hu : M-(l+1) ≤ M := by omega
  have hd := diag η v hu
  have hf := off η v hu
  rw [show M-(M-(l+1)) = l+1 by omega,show M-(l+1)+1 = M-l by omega] at hd hf
  unfold quot joint old
  cases hx : x i
  · rw [gate_up _ _ _ _ hl.le hx,gate_up _ _ _ _ hl hx,gate_up _ _ _ _ (by omega) hx]
    simp only [fresh_eq,hx,update_self,update_idem,(update_eq_self_iff (f:=x) (a:=i)).mpr hx.symm,
      Bool.true_eq_false,Bool.false_eq_true,ite_true,ite_false,Nat.succ_sub_one,
      show M-1-l=M-(l+1) by omega]
    have hq := off η v hl.le
    cases l with
    | zero =>
      rw [p_zero] at hq
      rw [p_zero]
      linear_combination -f true 0 x * hd + f false 0 (update x i true) * hq
    | succ l =>
      simp only [Nat.add_sub_cancel]
      linear_combination -f true (l+1) x * hd + f false (l+1) (update x i true) * hq
  · rw [gate_down _ _ _ _ hl.le hx,gate_down _ _ _ _ hl hx,gate_down _ _ _ _ (by omega) hx]
    simp only [fresh_eq,hx,update_self,update_idem,(update_eq_self_iff (f:=x) (a:=i)).mpr hx.symm,
      Bool.true_eq_false,Bool.false_eq_true,ite_true,ite_false,show M-1-l=M-(l+1) by omega]
    linear_combination f false (l+1) x * diag η v hl.le - f true (l+1) (update x i false) * hf

end XXZ.Step61.Site.Fusion.Spin

end

