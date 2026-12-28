import XXZ.PhaseFourSiteFusionTurn

/-! Matrix actions of the two boundaries on a pair of auxiliary
spaces, and on the symmetric subspace and its quotient. -/
noncomputable section
open Complex
namespace XXZ.Step61.Site.Fusion.Spin
open Zhou
variable {I : Type} {M l : ℕ} {η u : ℂ}

def bridge (M : ℕ) (η v : ℂ) (f : Space I) : Space I := fun a l x =>
  if a then S η v l * f true l x + p η (M-l) * f false (l+1) x
  else S η v (M-l) * f false l x + p η l * f true (l-1) x

def atLeft (M : ℕ) (η u : ℂ) (f : Space I) : Space I := fun a l x =>
  leftD (cshift η u) M l * bridge M η (2*u+M*η) f a l x

def atRight (M : ℕ) (η u : ℂ) (f : Space I) : Space I := fun a l x =>
  if a then
    b η u (M+1+(M-l)) * (rightD (cshift η u) M l * f true l x) -
      p η (M-l) * (rightD (cshift η u) M (l+1) * f false (l+1) x)
  else
    b η u (M+1+l) * (rightD (cshift η u) M l * f false l x) -
      p η l * (rightD (cshift η u) M (l-1) * f true (l-1) x)

def diagAux (d : ℕ → ℂ) (f : Aux I) : Aux I := fun l x => d l * f l x

theorem bridge_up (η u : ℂ) (f : Space I) (hl : l ≤ M) (x : I → Bool) :
    bridge M η (2*u+M*η) f false l x =
      b η u (2*M-l) * f false l x + p η l * f true (l-1) x := by
  simp only [bridge,Bool.false_eq_true,ite_false,S,b]
  rw [show 2*M-l=M+(M-l) by omega,Nat.cast_add,add_mul,add_assoc (2*u) ((M:ℂ)*η)]

theorem bridge_down (η u : ℂ) (M l : ℕ) (f : Space I) (x : I → Bool) :
    bridge M η (2*u+M*η) f true l x =
      b η u (M+l) * f true l x + p η (M-l) * f false (l+1) x := by
  simp only [bridge,ite_true,S,b]
  rw [Nat.cast_add,add_mul,add_assoc (2*u) ((M:ℂ)*η)]

theorem left_sym (hc : ∀ j, cshift η u j ≠ 0) (hl : l ≤ M) (f : Aux I) (a : Bool)
    (x : I → Bool) :
    atLeft M η u (inc f) a l x =
      b η u (2*M) * inc (diagAux (leftD (cshift η u) (M+1)) f) a l x := by
  obtain ⟨hu,hd⟩ := left_top hc hl
  rw [show 2*M-(M-l)=M+l by omega] at hd
  unfold atLeft
  cases a
  · rw [bridge_up _ _ _ hl]
    simp only [inc,diagAux,Bool.toNat_false,Bool.toNat_true,Nat.add_zero]
    cases l with
    | zero =>
      rw [p_zero,zero_mul,add_zero]
      rw [p_zero,add_zero] at hu
      linear_combination f 0 x * hu
    | succ l =>
      rw [Nat.succ_sub_one]
      linear_combination f (l+1) x * hu
  rw [bridge_down]
  simp only [inc,diagAux,Bool.toNat_false,Bool.toNat_true,Nat.add_zero]
  linear_combination f (l+1) x * hd

theorem right_sym (hc : ∀ j, cshift η u j ≠ 0) (hl : l ≤ M) (f : Aux I) (a : Bool)
    (x : I → Bool) :
    atRight M η u (inc f) a l x =
      b η u (M+1) * inc (diagAux (rightD (cshift η u) (M+1)) f) a l x := by
  cases a <;> simp only [atRight,inc,diagAux,Bool.toNat_false,Bool.toNat_true,Nat.add_zero,
    Bool.false_eq_true,ite_false,ite_true]
  · cases l with
    | zero => simp [rightD,p_zero]
    | succ l =>
      have ht := right_top hc hl
      rw [Nat.succ_sub_one] at ht ⊢
      linear_combination f (l+1) x * ht
  linear_combination f (l+1) x * right_bottom hc hl

theorem left_quot (hc : ∀ j, cshift η u j ≠ 0) (hl : l ≤ M) (f : Space I)
    (x : I → Bool) :
    quot (atLeft (M+1) η u f) l x =
      (b η u M * cshift η u (M+1) / cshift η u M) *
        diagAux (leftD (cshift η u) M) (quot f) l x := by
  have ht := left_low hc hl
  have hq := left_top hc (show l ≤ M+1 by omega)
  have hr := left_top hc (show l+1 ≤ M+1 by omega)
  have he := hq.2.trans hr.1.symm
  rw [show 2*(M+1)-(M+1-l)=M+1+l by omega] at he
  unfold quot atLeft diagAux
  rw [bridge_down,bridge_up _ _ _ (by omega),Nat.add_sub_cancel]
  linear_combination (f true l x - f false (l+1) x) * ht + f false (l+1) x * he

theorem right_quot (hc : ∀ j, cshift η u j ≠ 0) (hl : l ≤ M) (f : Space I)
    (x : I → Bool) :
    quot (atRight (M+1) η u f) l x =
      (b η u (2*(M+2)) * cshift η u (M+1) / cshift η u (M+2)) *
        diagAux (rightD (cshift η u) M) (quot f) l x := by
  have ht := right_low hc hl
  have he := (right_bottom hc (show l ≤ M+1 by omega)).trans
    (right_top hc (show l+1 ≤ M+1 by omega)).symm
  rw [Nat.add_sub_cancel,show M+1+1+(M+1-l)=2*(M+2)-(l+1) by omega] at he
  simp only [quot,atRight,diagAux,Bool.false_eq_true,ite_false,ite_true,Nat.add_sub_cancel,
    show M+1+1+(M+1-l)=2*(M+2)-(l+1) by omega]
  linear_combination (f true l x - f false (l+1) x) * ht + f false (l+1) x * he

end XXZ.Step61.Site.Fusion.Spin

end
