import XXZ.PhaseFourSiteFusionSpin

/-! Both boundary matrices when the last auxiliary spin is split
off (Zhou, Appendix B and step60_literature (5)). The common factors
are retained in the trace, so neither boundary needs a limit. -/
noncomputable section
open Complex
namespace XXZ.Step61.Site.Fusion.Spin
open Zhou

variable {M l : ℕ} {η u : ℂ} {c : ℕ → ℂ}

theorem left_increment (hc : ∀ j, c j ≠ 0) (hl : l ≤ M) :
    leftD c (M+1) l = leftD c M l * c (M-l) / c M ∧
    leftD c (M+1) (l+1) = leftD c M l * c l / c M := by
  have hh : leftD c (M+1) l = leftD c M l * c (M-l) / c M := by
    induction l with
    | zero => simp [leftD,hc]
    | succ l ih =>
      rw [leftD_succ,ih (by omega),leftD_succ,show M+1-1-l=M-l by omega,
        show M-1-l=M-(l+1) by omega]
      field_simp [hc]
  refine ⟨hh,?_⟩
  rw [leftD_succ,hh,show M+1-1-l=M-l by omega]
  field_simp [hc]

theorem right_increment (hc : ∀ j, c j ≠ 0) (hl : l ≤ M) :
    rightD c (M+1) l = rightD c M l * c (M+1) / c (M+1-l) ∧
    rightD c (M+1) (l+1) = rightD c M l * c (M+1) / c (l+1) := by
  have hh : rightD c (M+1) l = rightD c M l * c (M+1) / c (M+1-l) := by
    induction l with
    | zero => simp [rightD,hc]
    | succ l ih =>
      rw [rightD_succ,ih (by omega),rightD_succ,Nat.add_sub_add_right]
      field_simp [hc]
  refine ⟨hh,?_⟩
  rw [rightD_succ,hh]
  field_simp [hc]

theorem sum_sinh (x y : ℂ) : sinh (x+y) + sinh (x-y) = 2*sinh x*cosh y := by
  rw [sinh_add,sinh_sub]
  ring

theorem subtract_sinh (x y z : ℂ) :
    sinh (x+y)*cosh (z-y) - sinh y * cosh (x-z+y) = sinh x * cosh z := by
  rw [sinh_add,cosh_sub,cosh_add,cosh_sub,sinh_sub]
  linear_combination sinh x * cosh z * cosh_sq_sub_sinh_sq y

theorem sum_entry (hc : ∀ j, cshift η u j ≠ 0) (hl : l ≤ M) :
    b η u (2*M-l) + p η l = b η u (2*M) * cshift η u (M-l) / cshift η u M := by
  rw [b_even]
  have he := sum_sinh (shift η u M) (shift η u (M-l))
  rw [show shift η u M + shift η u (M-l) = 2*u+((2*M-l:ℕ):ℂ)*η by
        unfold shift; rw [Nat.cast_sub hl,Nat.cast_sub (by omega : l ≤ 2*M)]; push_cast; ring,
      show shift η u M - shift η u (M-l) = l*η by unfold shift; rw [Nat.cast_sub hl]; ring] at he
  rw [b,p,he]
  change _ * cosh (shift η u (M-l)) = _
  unfold cshift at hc ⊢
  field_simp [hc]

end XXZ.Step61.Site.Fusion.Spin

end

noncomputable section
open Complex
namespace XXZ.Step61.Site.Fusion.Spin
open Zhou

variable {M N l k : ℕ} {η u : ℂ}

theorem sub_entry (η u : ℂ) (hl : l ≤ N) (he : M+l=N+k) :
    b η u (M+l) * cshift η u (N-l) - p η l * cshift η u k =
      b η u M * cshift η u N := by
  have h := subtract_sinh (2*u+M*η) (l*η) (u+N*η)
  have hk : (M:ℂ)+l=N+k := by exact_mod_cast he
  rw [show 2*u+M*η+l*η=2*u+((M+l:ℕ):ℂ)*η by push_cast;ring,
    show u+N*η-l*η=u+((N-l:ℕ):ℂ)*η by rw [Nat.cast_sub hl];ring,
    show 2*u+M*η-(u+N*η)+l*η=u+k*η by linear_combination η*hk] at h
  exact h

theorem left_top (hc : ∀ j, cshift η u j ≠ 0) (hl : l ≤ M) :
    leftD (cshift η u) M l * (b η u (2*M-l) + p η l) =
      b η u (2*M) * leftD (cshift η u) (M+1) l ∧
    leftD (cshift η u) M l * (b η u (2*M-(M-l)) + p η (M-l)) =
      b η u (2*M) * leftD (cshift η u) (M+1) (l+1) := by
  obtain ⟨h₁,h₂⟩ := left_increment hc hl
  rw [sum_entry hc hl,sum_entry hc (show M-l≤M by omega),h₁,h₂,
    show M-(M-l)=l by omega]
  constructor <;> ring

theorem left_low (hc : ∀ j, cshift η u j ≠ 0) (hl : l ≤ M) :
    leftD (cshift η u) (M+1) l * b η u (M+1+l) -
      leftD (cshift η u) (M+1) (l+1) * p η (l+1) =
      (b η u M * cshift η u (M+1) / cshift η u M) * leftD (cshift η u) M l := by
  have ht := sub_entry (l:=l+1) (N:=M+1) (M:=M) (k:=l) η u (by omega) (by omega)
  rw [Nat.add_sub_add_right,show M+(l+1)=M+1+l by omega] at ht
  obtain ⟨h₁,h₂⟩ := left_increment hc hl
  rw [h₁,h₂]
  field_simp [hc]
  linear_combination leftD (cshift η u) M l * ht

theorem right_low (hc : ∀ j, cshift η u j ≠ 0) (hl : l ≤ M) :
    rightD (cshift η u) (M+1) l * (b η u (2*(M+2)-(l+1))+p η (l+1)) =
      (b η u (2*(M+2)) * cshift η u (M+1) / cshift η u (M+2)) *
        rightD (cshift η u) M l := by
  rw [sum_entry hc (by omega : l+1≤M+2),(right_increment hc hl).1,
    show M+2-(l+1) = M+1-l by omega]
  field_simp [hc]

theorem right_top (hc : ∀ j, cshift η u j ≠ 0) (hl : l ≤ M) :
    b η u (M+1+l) * rightD (cshift η u) M l -
      p η l * rightD (cshift η u) M (l-1) =
        b η u (M+1) * rightD (cshift η u) (M+1) l := by
  cases l with
  | zero => simp [p_zero,rightD]
  | succ l =>
    have ht := sub_entry (l:=l+1) (N:=M+1) (M:=M+1) (k:=l+1) η u (by omega) rfl
    rw [Nat.add_sub_add_right] at ht
    rw [Nat.add_sub_cancel,(right_increment hc (show l≤M by omega)).2,rightD_succ]
    field_simp [hc]
    linear_combination rightD (cshift η u) M l * ht

theorem right_bottom (hc : ∀ j, cshift η u j ≠ 0) (hl : l ≤ M) :
    b η u (M+1+(M-l)) * rightD (cshift η u) M l -
      p η (M-l) * rightD (cshift η u) M (l+1) =
        b η u (M+1) * rightD (cshift η u) (M+1) (l+1) := by
  have ht := sub_entry (l:=M-l) (N:=M+1) (M:=M+1) (k:=M-l) η u (by omega) rfl
  rw [show M+1-(M-l)=l+1 by omega] at ht
  rw [(right_increment hc hl).2,rightD_succ]
  field_simp [hc]
  linear_combination rightD (cshift η u) M l * ht

end XXZ.Step61.Site.Fusion.Spin

end
