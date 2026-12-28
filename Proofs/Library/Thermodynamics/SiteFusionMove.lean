import XXZ.PhaseFourSiteFusionEnds

/-! The Yang–Baxter move at a single site for the already
restricted symmetric auxiliary matrix and the last spin.
The sum v+w of the two local parameters is independent of
the inhomogeneity (Zhou, Appendix B). -/
noncomputable section
open Complex Function
namespace XXZ.Step61.Site.Fusion.Spin

variable {I : Type} [DecidableEq I] {M l : ℕ}

theorem triangle (η v w : ℂ) (k : ℕ) :
    S η v k * sinh w + S η (v+w) (k+1) * sinh η =
      S η v (k+1) * sinh (w+η) ∧
    S η v k * sinh η + S η (v+w) (k+1) * sinh w =
      S η (v+w) k * sinh (w+η) := by
  have g := difference (v+w+k*η) w η
  rw [show v+w+k*η-w=v+k*η by ring] at g
  rw [s_succ,s_succ]
  unfold S
  constructor
  · have f := difference (v+k*η+η) η w
    rw [show v+k*η+η+w=v+w+k*η+η by ring,show v+k*η+η-η=v+k*η by ring,
      add_comm η w] at f
    linear_combination -f
  linear_combination -g

theorem middle_eq (η v w : ℂ) (k l : ℕ) :
    sinh η * (S η v k * S η (v+w) l - S η v l * S η (v+w) k) =
      sinh w * (p η k * p η (l+1) - p η l * p η (k+1)) := by
  have h := difference (v+k*η) (v+l*η) w
  rw [show v+k*η+w=v+w+k*η by ring,show v+l*η+w=v+w+l*η by ring,
    show v+k*η-(v+l*η)=k*η-l*η by ring] at h
  have g := difference (k*η) (l*η) η
  unfold S p
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  linear_combination sinh η * h - sinh w * g

theorem old_eq (M : ℕ) (η v : ℂ) (i : I) (f : Space I) (b : Bool) (l : ℕ)
    (x : I → Bool) :
    old M η v i f b l x =
      if x i then S η v l * f b l x + p η (M-l) * f b (l+1) (update x i false)
      else S η v (M-l) * f b l x + p η l * f b (l-1) (update x i true) := by
  cases hx : x i
  · simp only [old,gate,hx,Bool.false_eq_true,ite_false,S,p]
    split
    · rfl
    simp [show l=0 by omega]
  simp only [old,gate,hx,ite_true,S,p]
  split
  · rfl
  simp [show M-l=0 by omega]

theorem previous (η v w : ℂ) (k : ℕ) :
    p η k * (S η v (k-1) * sinh w + S η (v+w) k * sinh η) =
      p η k * (S η v k * sinh (w+η)) ∧
    p η k * (S η v (k-1) * sinh η + S η (v+w) k * sinh w) =
      p η k * (S η (v+w) (k-1) * sinh (w+η)) := by
  cases k with
  | zero => simp [p_zero]
  | succ k =>
    rw [Nat.add_sub_cancel]
    exact ⟨congrArg (p η (k+1) * ·) (triangle η v w k).1,
      congrArg (p η (k+1) * ·) (triangle η v w k).2⟩

set_option maxHeartbeats 1200000 in
theorem move (η v w : ℂ) (i : I) (f : Space I) (hl : l ≤ M) (b : Bool)
    (x : I → Bool) :
    old M η v i (bridge M η (v+w) (fresh η w i f)) b l x =
      fresh η w i (bridge M η (v+w) (old M η v i f)) b l x := by
  obtain ⟨ha,hb⟩ := triangle η v w l
  obtain ⟨hc,hd⟩ := triangle η v w (M-l)
  cases b <;> cases hx : x i
  · simp only [old_eq,bridge,fresh,hx,update_self,update_idem,
      (update_eq_self_iff (f:=x) (a:=i)).mpr hx.symm,Bool.false_eq_true,Bool.true_eq_false,
      ite_false,ite_true]
    cases l with
    | zero => simp [p_zero];ring
    | succ l =>
      simp only [Nat.succ_sub_one,show M-l=M-(l+1)+1 by omega]
      linear_combination p η (l+1) * f true l x * hc +
        p η (l+1) * f false l (update x i true) * hd
  · simp only [old_eq,bridge,fresh,hx,update_self,update_idem,
      (update_eq_self_iff (f:=x) (a:=i)).mpr hx.symm,
      Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true,Nat.add_sub_cancel]
    have ht := middle_eq η v w l (M-l)
    have hr := (previous η v w (M-l)).2
    have he := (previous η v w l).1
    rw [show M-(l+1)=M-l-1 by omega]
    cases l with
    | zero =>
      simp only [p_zero,zero_mul] at ht ⊢
      linear_combination f true 0 (update x i false) * ht -
        f false 1 (update x i false) * hr
    | succ l =>
      simp only [Nat.succ_sub_one,show M-l=M-(l+1)+1 by omega]
      simp only [Nat.add_sub_cancel] at he
      linear_combination f true (l+1) (update x i false) * ht -
        f false (l+1+1) (update x i false) * hr - f true l x * he
  · simp only [old_eq,bridge,fresh,hx,update_self,update_idem,
      (update_eq_self_iff (f:=x) (a:=i)).mpr hx.symm,
      Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true,Nat.add_sub_cancel]
    have ht := middle_eq η v w (M-l) l
    have hr := (previous η v w (M-l)).1
    have he := (previous η v w l).2
    rw [show M-(l+1)=M-l-1 by omega]
    cases l with
    | zero =>
      simp only [p_zero,zero_mul] at ht ⊢
      linear_combination f false 0 (update x i true) * ht - f false 1 x * hr
    | succ l =>
      simp only [Nat.succ_sub_one,show M-l=M-(l+1)+1 by omega]
      simp only [Nat.add_sub_cancel] at he
      linear_combination f false (l+1) (update x i true) * ht -
        f false (l+1+1) x * hr - f true l (update x i true) * he
  · simp only [old_eq,bridge,fresh,hx,update_self,update_idem,
      (update_eq_self_iff (f:=x) (a:=i)).mpr hx.symm,Bool.false_eq_true,Bool.true_eq_false,
      ite_false,ite_true]
    linear_combination p η (M-l) * f false (l+1) x * ha +
      p η (M-l) * f true (l+1) (update x i false) * hb

end XXZ.Step61.Site.Fusion.Spin

end

