import XXZ.PhaseFourSiteJacSite
import XXZ.PhaseFourSiteJacOrdering

/-! Coefficient-level form of the compressed Jacobian. A single
formula also applies to the remainder equation in Step 68, with
an arbitrary monomial degree 2N. -/
noncomputable section
open Complex Polynomial Finset Matrix
namespace XXZ.Step70.Volume.Window
open Step68.Shift
variable {n q b p a N : ℕ} {w : Window n q b p a}
  {M : Matrix (Fin (2*q)) (Fin (2*q)) ℂ}

def rowValue (w : Window n q b p a) (N : ℕ) (c : Fin (2*q) → ℂ) (i : Fin q) (e : Bool) :=
  w.rowLog N (positions c) i e - transfers c i

def rawRows (w : Window n q b p a) (N : ℕ) (c : Fin (2*q) → ℂ) :=
  mix w.pairs w.γ *ᵥ fun j => w.rowValue N c (w.enum j).1 (w.enum j).2

def Acts (w : Window n q b p a) (N : ℕ) (M : Matrix (Fin (2*q)) (Fin (2*q)) ℂ) :=
  ∀ c, M *ᵥ c = w.rawRows N c

theorem acts_of_pulled
    (hM : ∀ c, M *ᵥ c=mix w.pairs w.γ *ᵥ w.pulled (X^(2*N)) c)
    (hc : ∀ i e, ((X:ℂ[X])^(2*N)).eval (y w.η (w.v i) e) ≠ 0)
    (he : ∀ i e, ((X:ℂ[X])^(2*N)).eval (y w.η (w.v i) e) = -w.t i*Step68.Shift.U w.η w.v w.Q₀ i e) :
    w.Acts N M := by
  intro c
  rw [hM,rawRows]
  apply congrArg (mix w.pairs w.γ *ᵥ ·)
  funext j
  exact congrArg (· - transfers c (w.enum j).1) (row_formula _ (hc _ _)
    (right_ne_zero_of_mul ((he _ _).symm.trans_ne (hc _ _))))

theorem jacobian_acts {l B K : ℝ} (h : w.Regular l B K)
    {x : Step37.FcWronskian.Index n → ℂ}
    (hQ : Step37.FcWronskian.Q n x=w.Q₀*block w.v) (hT : Step37.FcWronskian.T n x=w.T)
    (hx : Step37.FcWronskian.site n (cosh w.η) x=X^(2*n)) :
    w.Acts n (w.targetMatrix*Step65.Det.J (cosh w.η) x*w.sourceMatrix) :=
  acts_of_pulled (jacobian_action h hQ hT hx) (cvals_nonzero h.center_ne)
    ((w.site_evaluation h.angle_ne).equal hQ hT (mapCoeff_zero hx))

namespace Arrangement
variable {I : Type} [DecidableEq I] [Fintype I] {d : I → ℕ} (A : w.Arrangement d)

def column (k : Label d) : Fin (2*q) → ℂ := fun i => A.write i k

theorem raw_entry (h : w.Acts N M) (i k : Label d) :
    (A.adjust*M*A.write) i k = (A.adjust *ᵥ (w.rawRows N (A.column k))) i := by
  rw [←h]
  exact congrFun (mulVec_mulVec (A.column k) A.adjust M).symm i

omit [Fintype I] in
theorem column_position (k : Label d) (x : Mark d) :
    positions (A.column k) (A.member x)=posRow x k :=
  A.write_pos x k

omit [Fintype I] in
theorem column_transfer (k : Label d) (x : Mark d) :
    transfers (A.column k) (A.member x)=if k=.inr x then 1 else 0 :=
  A.write_t x k

omit [Fintype I] in
theorem column_centre (i : I) (j : Fin q) :
    positions (A.column (.inl (.inr i))) j = if (A.member.symm j).1=i then 1 else 0 := by
  obtain ⟨x,rfl⟩ := A.member.surjective j
  rw [column_position,Equiv.symm_apply_apply]
  rfl

omit [Fintype I] in
theorem column_zero (x : Mark d) : positions (A.column (.inr x))=0 := by
  funext j
  obtain ⟨y,rfl⟩ := A.member.surjective j
  rw [column_position]
  rfl

omit [Fintype I] in
theorem column_diff (k : Label d) (g : Edge d) :
    positions (A.column k) (A.member (prev g))-positions (A.column k) (A.member g.val) =
      if (.inl (.inl g):Label d)=k then 1 else 0 := by
  rw [column_position,column_position,difference_pos]

omit [Fintype I] in
theorem column_bound (k : Label d) (j : Fin q) :
    ‖positions (A.column k) j‖ ≤ 1 ∧ ‖transfers (A.column k) j‖ ≤ 1 :=
  ⟨A.bound_write _ _,A.bound_write _ _⟩

theorem scale_entry (h : w.Acts N M) (k : Label d) (g : Edge d) :
    (A.adjust*M*A.write) (.inl (.inl g)) k =
      w.γ (A.edge g)*w.rowValue N (A.column k) (A.member (prev g)) true := by
  rw [A.raw_entry h,A.adjusts_position,A.scale]
  unfold rawRows
  rw [(mix_action w.pairs w.γ _).1]
  simp only [A.left]

theorem diff_entry (h : w.Acts N M) (k : Label d) (g : Edge d) :
    (A.adjust*M*A.write) (.inr g.val) k =
      w.rowValue N (A.column k) (A.member (prev g)) true-
        w.rowValue N (A.column k) (A.member g.val) false := by
  rw [A.raw_entry h,A.adjusts_transfer,ite_eq_right g.property.ne',A.difference]
  unfold rawRows
  rw [(mix_action w.pairs w.γ _).2.1]
  simp only [A.left,A.right]

theorem head_entry (h : w.Acts N M) (k : Label d) (i : I) :
    (A.adjust*M*A.write) (.inr (front A.positive i)) k =
      -w.rowValue N (A.column k) (A.member (front A.positive i)) false := by
  obtain ⟨j,hj,hj'⟩ := A.first i
  rw [A.raw_entry h,A.adjusts_transfer,ite_eq_left (show (front A.positive i).2.val=0 from rfl),hj]
  unfold rawRows
  rw [(mix_action w.pairs w.γ _).2.2,hj']

theorem phase_entry (h : w.Acts N M) (k : Label d) (i : I) :
    (A.adjust*M*A.write) (.inl (.inr i)) k =
      ∑ j : Fin (d i), (w.rowLog N (positions (A.column k)) (A.member ⟨i,j⟩) true -
        w.rowLog N (positions (A.column k)) (A.member ⟨i,j⟩) false) := by
  let f := fun j : Fin (d i) => w.rowValue N (A.column k) (A.member ⟨i,j⟩) true
  let g := fun j : Fin (d i) => w.rowValue N (A.column k) (A.member ⟨i,j⟩) false
  let z := fun j : Fin (d i) => (A.adjust*M*A.write) (.inr ⟨i,j⟩) k
  have hz : z ⟨0,A.positive i⟩ = -g ⟨0,A.positive i⟩ := A.head_entry h k i
  have hd (l j : Fin (d i)) (hj : l.val+1=j.val) : z j=f l-g j := by
    let e : Edge d := ⟨⟨i,j⟩,show 0<j.val by omega⟩
    have he : prev e=⟨i,l⟩ :=
      mark_ext rfl (show j.val-1=l.val by omega)
    have hx := A.diff_entry h k e
    rw [he] at hx
    exact hx
  have hr : w.rawRows N (A.column k) (A.rows (.inl (.inr i))) =
      f ⟨d i-1,by have := A.positive i;omega⟩ := by
    obtain ⟨j,hj,hj'⟩ := A.last i
    rw [hj,rawRows,(mix_action w.pairs w.γ _).2.2,hj']
    rfl
  rw [A.raw_entry h,A.adjusts_phase,hr]
  simp only [←A.raw_entry h]
  refine (telescoping (A.positive i) f g z hz hd).trans ?_
  refine sum_congr rfl fun j _ => ?_
  simp only [f,g,rowValue]
  ring

end Arrangement
end XXZ.Step70.Volume.Window
end

/-! Exact transfer block and the off-diagonal phase derivative.
The centre of each string moves all of its members with speed one. -/
noncomputable section
open Complex Finset Matrix
namespace XXZ.Step70.Volume.Window
open Step68.Shift
variable {n q b p a N : ℕ} {w : Window n q b p a}
  {M : Matrix (Fin (2*q)) (Fin (2*q)) ℂ}

theorem rowLog_zero (w : Window n q b p a) (N : ℕ) (i : Fin q) (e : Bool) :
    w.rowLog N 0 i e = 0 := by
  simp [rowLog,fixedLog,pairLog]

namespace Arrangement
variable {I : Type} [DecidableEq I] [Fintype I] {d : I → ℕ} (A : w.Arrangement d)

theorem transfer_entry (h : w.Acts N M) (x y : Mark d) :
    (A.adjust*M*A.write) (.inr x) (.inr y) = (1-precede d) x y := by
  by_cases hx : x.2.val=0
  · have he : x=front A.positive x.1 := mark_ext rfl hx
    generalize x.1=i at he
    subst x
    rw [A.head_entry h,rowValue,A.column_zero,rowLog_zero,A.column_transfer]
    simp [Matrix.one_apply,precede,front,eq_comm]
  let g : Edge d := ⟨x,Nat.pos_of_ne_zero hx⟩
  have he : x.1=y.1 ∧ x.2.val=y.2.val+1 ↔ y=prev g := by
    constructor
    · rintro ⟨hi,hj⟩
      exact mark_ext hi.symm (show y.2.val=x.2.val-1 by omega)
    rintro rfl
    exact ⟨rfl,show x.2.val=x.2.val-1+1 by omega⟩
  rw [A.diff_entry h _ g]
  simp only [rowValue,column_zero,rowLog_zero,column_transfer,Matrix.sub_apply,
    Matrix.one_apply,precede,Matrix.of_apply,Sum.inr.injEq]
  change (0-(if y=prev g then 1 else 0))-(0-(if y=x then 1 else 0)) =
    (if x=y then 1 else 0)-(if x.1=y.1 ∧ x.2.val=y.2.val+1 then 1 else 0)
  rw [if_congr he rfl rfl,if_congr (eq_comm (a:=x) (b:=y)) rfl rfl]
  ring

theorem phase_transfer (h : w.Acts N M) (i : I) (x : Mark d) :
    (A.adjust*M*A.write) (.inl (.inr i)) (.inr x)=0 := by
  rw [A.phase_entry h,A.column_zero]
  simp [rowLog_zero]

theorem centre_other (N : ℕ) {i j : I} (hne : i≠j) (x : Fin (d i)) (e : Bool) :
    w.rowLog N (positions (A.column (.inl (.inr j)))) (A.member ⟨i,x⟩) e =
      ∑ y : Fin (d j), w.speed (A.member ⟨j,y⟩)/
        (z w.η (w.v (A.member ⟨i,x⟩)) e-w.root (A.member ⟨j,y⟩)) := by
  let α := positions (A.column (.inl (.inr j)))
  let k := A.member ⟨i,x⟩
  have hα : α k=0 := by simp [α,k,column_centre,hne]
  have hf : w.fixedLog N α k e=0 := by simp [fixedLog,hα]
  have he : w.pairLog α k e k=0 := by simp [pairLog,hα]
  change w.rowLog N α k e=_
  rw [rowLog,hf,sum_erase_eq_sub (mem_univ k),he,sub_zero,zero_sub]
  rw [←Equiv.sum_comp A.member (w.pairLog α k e),Fintype.sum_sigma,
    sum_eq_single_of_mem j (mem_univ j)]
  · rw [←sum_neg_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [pairLog,hα]
    simp [α,column_centre,k,neg_div]
  intro i' _ hi'
  refine sum_eq_zero fun y _ => ?_
  rw [pairLog,hα]
  simp [α,column_centre,hi']

def interaction (i j : I) :=
  ∑ x : Fin (d i), ∑ y : Fin (d j),
    (w.speed (A.member ⟨j,y⟩)/(w.plus (A.member ⟨i,x⟩)-w.root (A.member ⟨j,y⟩))-
    w.speed (A.member ⟨j,y⟩)/(w.minus (A.member ⟨i,x⟩)-w.root (A.member ⟨j,y⟩)))

theorem phase_other (h : w.Acts N M) {i j : I} (hne : i≠j) :
    (A.adjust*M*A.write) (.inl (.inr i)) (.inl (.inr j))=A.interaction i j := by
  rw [A.phase_entry h,interaction]
  exact sum_congr rfl fun x _ => by
    rw [A.centre_other N hne x true,A.centre_other N hne x false,←sum_sub_distrib]
    rfl

end Arrangement
end XXZ.Step70.Volume.Window
end

