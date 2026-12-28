import XXZ.PhaseFourSiteJacRows

/-! The common term in two adjacent rows. Here v=w/2, so
the difference factor contributes coth(γ/2) dγ/2 to d log U.
The error after multiplication by γ is bounded linearly in |γ|. -/
noncomputable section
open Complex Finset
namespace XXZ.Step70.Volume.Window
open Step68.Shift
variable {n q b p a N : ℕ} {w : Window n q b p a}



theorem halfCoth_neg (u : ℂ) : halfCoth (-u)= -halfCoth u := by
  simp [halfCoth,div_neg]

theorem difference (x y : ℂ) :
    base x-base y=sinh (x-y)*sinh (x+y) := by
  rw [base,base,sinh_sub,sinh_add]
  linear_combination sinh y^2*cosh_sq_sub_sinh_sq x - sinh x^2*cosh_sq_sub_sinh_sq y

theorem factor_speed (x y u v : ℂ) (hne : base x-base y≠0) :
    (sinh (2*x)/2*u-sinh (2*y)/2*v)/(base x-base y) =
      halfCoth (x-y)*(u-v)+halfCoth (x+y)*(u+v) := by
  rw [difference,mul_ne_zero_iff] at hne
  obtain ⟨hd,hs⟩ := hne
  rw [difference,show 2*x=x-y+(x+y) by ring,show 2*y=x+y-(x-y) by ring,
    sinh_add (x-y) (x+y),sinh_sub (x+y) (x-y)]
  unfold halfCoth
  field_simp
  ring

theorem pair_split (α : Fin q → ℂ) {i j : Fin q} {e : Bool}
    (hne : z w.η (w.v i) e-w.root j ≠ 0) :
    w.pairLog α i e j =
      halfCoth (w.fullArg i e-w.v j)*(α i-α j)+
      halfCoth (w.fullArg i e+w.v j)*(α i+α j) :=
  factor_speed (w.fullArg i e) (w.v j) (α i) (α j) hne

theorem sinh_cosh_error (u : ℂ) (h : ‖u‖ ≤ 1) :
    ‖sinh u-u‖ ≤ ‖u‖^2 ∧ ‖cosh u-1‖ ≤ ‖u‖^2 := by
  let f (u : ℂ) := exp u-1-u
  have h₁ : ‖f u‖ ≤ ‖u‖^2 := norm_exp_sub_one_sub_id_le h
  have h₂ : ‖f (-u)‖ ≤ ‖u‖^2 := by
    simpa only [norm_neg] using norm_exp_sub_one_sub_id_le (x:=-u) (by simpa using h)
  constructor
  · rw [show sinh u-u=(f u-f (-u))/2 by unfold f sinh;ring,norm_div,Complex.norm_ofNat]
    linarith only [h₁,h₂,norm_sub_le (f u) (f (-u))]
  rw [show cosh u-1=(f u+f (-u))/2 by unfold f cosh;ring,norm_div,Complex.norm_ofNat]
  linarith only [h₁,h₂,norm_add_le (f u) (f (-u))]

theorem gap_error (γ : ℂ) (h : ‖γ‖≤1) (hn : sinh (γ/2) ≠ 0) :
    ‖1-γ*halfCoth (γ/2)‖ ≤ 2*‖γ‖ := by
  let u := γ/2
  have hg : γ=2*u := by unfold u;ring
  have hg' := congrArg norm hg
  rw [norm_mul,Complex.norm_ofNat] at hg'
  have hu : ‖u‖ ≤ 1/2 := by linarith only [h,hg']
  have hu' : ‖u‖ ≤ 1 := by linarith only [hu]
  obtain ⟨ha,hb⟩ := sinh_cosh_error u hu'
  have hc : ‖u*(cosh u-1)‖ ≤ ‖u‖^2 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu').trans hb
  have hl : ‖u‖ ≤ 2*‖sinh u‖ := by
    nlinarith only [ha,norm_sub_norm_le u (sinh u),norm_sub_rev u (sinh u),
      mul_le_mul_of_nonneg_left hu (norm_nonneg u)]
  have he : 1-γ*halfCoth (γ/2) = ((sinh u-u)-u*(cosh u-1))/sinh u := by
    change 1-γ*halfCoth u=_
    change sinh u≠0 at hn
    rw [hg,halfCoth]
    field_simp
    ring
  rw [he,norm_div,div_le_iff₀ (norm_pos_iff.mpr hn),hg']
  apply (norm_sub_le _ _).trans
  nlinarith only [ha,hc,mul_le_mul_of_nonneg_left hl (norm_nonneg u)]

def without (w : Window n q b p a) (N : ℕ) (α : Fin q → ℂ) (i : Fin q) (e : Bool) (j : Fin q) :=
  w.fixedLog N α i e -
    (∑ k ∈ (univ.erase i).erase j, w.pairLog α i e k) -
    halfCoth (w.fullArg i e+w.v j)*(α i+α j)

theorem split_neighbor (N : ℕ) (α : Fin q → ℂ) {i j : Fin q} {e : Bool} (hij : j≠i)
    (hne : z w.η (w.v i) e-w.root j ≠ 0) :
    w.rowLog N α i e = w.without N α i e j-halfCoth (w.fullArg i e-w.v j)*(α i-α j) := by
  rw [rowLog,←sum_erase_add _ _ (mem_erase.mpr ⟨hij,mem_univ j⟩),pair_split α hne,without]
  ring

end XXZ.Step70.Volume.Window
end

/-! Cancellation is exact in the difference row. Only the
scaled row retains the factor 1−γ coth(γ/2)/2. -/
noncomputable section
open Complex Matrix
namespace XXZ.Step70.Volume.Window
open Step68.Shift
variable {n q b p a N : ℕ} {w : Window n q b p a}
  {M : Matrix (Fin (2*q)) (Fin (2*q)) ℂ}
  {I : Type} [DecidableEq I] [Fintype I] {d : I → ℕ}

abbrev rowRegular (w : Window n q b p a) (N : ℕ) (c : Fin (2*q) → ℂ) (i : Fin q) (e : Bool)
    (j : Fin q) := w.without N (positions c) i e j-transfers c i

namespace Arrangement
variable (A : w.Arrangement d)

def leftRow (N : ℕ) (g : Edge d) (k : Label d) :=
  w.rowRegular N (A.column k) (A.member (prev g)) true (A.member g.val)

def rightRow (N : ℕ) (g : Edge d) (k : Label d) :=
  w.rowRegular N (A.column k) (A.member g.val) false (A.member (prev g))

def diagGap (g : Edge d) (k : Label d) : ℂ :=
  if (.inl (.inl g):Label d)=k then 1 else 0

omit [Fintype I] [DecidableEq I] in
theorem gap_left (g : Edge d) :
    w.fullArg (A.member (prev g)) true-w.v (A.member g.val) = w.γ (A.edge g)/2 := by
  rw [A.gap,fullArg,ite_eq_left rfl]
  ring

omit [Fintype I] [DecidableEq I] in
theorem gap_right (g : Edge d) :
    w.fullArg (A.member g.val) false-w.v (A.member (prev g)) = -(w.γ (A.edge g)/2) := by
  simp only [A.gap,fullArg,Bool.false_eq_true,ite_false]
  ring

omit [Fintype I] [DecidableEq I] in
theorem separated_left (g : Edge d)
    (hl : Step68.Shift.U w.η w.v w.Q₀ (A.member (prev g)) true ≠ 0) :
    z w.η (w.v (A.member (prev g))) true-w.root (A.member g.val) ≠ 0 :=
  (factors_ne hl).2.2 _ (A.member.injective.ne (prev_ne g).symm)

omit [Fintype I] [DecidableEq I] in
theorem nonzero_gap (g : Edge d)
    (hl : Step68.Shift.U w.η w.v w.Q₀ (A.member (prev g)) true ≠ 0) :
    sinh (w.γ (A.edge g)/2) ≠ 0 := by
  have hn := A.separated_left g hl
  change base (w.fullArg (A.member (prev g)) true)-base (w.v (A.member g.val)) ≠ 0 at hn
  rw [Window.difference,A.gap_left] at hn
  exact left_ne_zero_of_mul hn

omit [Fintype I] in
theorem left_decomp (N : ℕ) (g : Edge d) (k : Label d)
    (hl : Step68.Shift.U w.η w.v w.Q₀ (A.member (prev g)) true ≠ 0) :
    w.rowValue N (A.column k) (A.member (prev g)) true =
      A.leftRow N g k-halfCoth (w.γ (A.edge g)/2)*diagGap g k := by
  have hn := A.separated_left g hl
  rw [rowValue,split_neighbor _ _ (A.member.injective.ne (prev_ne g).symm) hn,
      A.gap_left,A.column_diff,leftRow,rowRegular,diagGap]
  ring

omit [Fintype I] in
theorem right_decomp (N : ℕ) (g : Edge d) (k : Label d)
    (hr : Step68.Shift.U w.η w.v w.Q₀ (A.member g.val) false ≠ 0) :
    w.rowValue N (A.column k) (A.member g.val) false =
      A.rightRow N g k-halfCoth (w.γ (A.edge g)/2)*diagGap g k := by
  have hne := A.member.injective.ne (prev_ne g)
  have hn := (factors_ne hr).2.2 _ hne
  rw [rowValue,split_neighbor _ _ hne hn,A.gap_right,halfCoth_neg,
      ←neg_sub (positions (A.column k) (A.member (prev g))),A.column_diff,
      rightRow,rowRegular,diagGap]
  ring

theorem diff_cancel (h : w.Acts N M) (g : Edge d) (k : Label d)
    (hl : Step68.Shift.U w.η w.v w.Q₀ (A.member (prev g)) true ≠ 0)
    (hr : Step68.Shift.U w.η w.v w.Q₀ (A.member g.val) false ≠ 0) :
    (A.adjust*M*A.write) (.inr g.val) k=A.leftRow N g k-A.rightRow N g k := by
  rw [A.diff_entry h,A.left_decomp N g k hl,A.right_decomp N g k hr]
  ring

theorem scale_cancel (h : w.Acts N M) (g : Edge d) (k : Label d)
    (hl : Step68.Shift.U w.η w.v w.Q₀ (A.member (prev g)) true ≠ 0) (hg : ‖w.γ (A.edge g)‖ ≤ 1) :
    ‖-diagGap g k-(A.adjust*M*A.write) (.inl (.inl g)) k‖ ≤
      ‖w.γ (A.edge g)‖*(2+‖A.leftRow N g k‖) := by
  have hd : ‖diagGap g k‖ ≤ 1 := by unfold diagGap;split <;> simp
  let γ := w.γ (A.edge g)
  have he : ‖(1-γ*halfCoth (γ/2))*diagGap g k‖ ≤ 2*‖γ‖ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hd).trans (gap_error γ hg (A.nonzero_gap g hl))
  rw [A.scale_entry h,A.left_decomp N g k hl]
  change ‖-diagGap g k-γ*(A.leftRow N g k-halfCoth (γ/2)*diagGap g k)‖ ≤ _
  rw [show -diagGap g k-γ*(A.leftRow N g k-halfCoth (γ/2)*diagGap g k) =
    -((1-γ*halfCoth (γ/2))*diagGap g k+γ*A.leftRow N g k) by ring,norm_neg]
  apply (norm_add_le _ _).trans
  rw [norm_mul γ]
  exact (add_le_add he (le_refl _)).trans_eq (by unfold γ;ring)

end Arrangement
end XXZ.Step70.Volume.Window
end


