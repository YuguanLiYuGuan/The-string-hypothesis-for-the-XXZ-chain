import XXZ.PhaseFourDetGramBalance
import XXZ.PhaseFourMinorConvert

/-! Step 70 determinant §4.1. A string of length d contributes
d−1 gaps and d transfer increments. Each gap is labelled by
its later member. The two unpaired rows occur precisely at
the ends of the strings. -/
noncomputable section
open Complex Matrix Finset
namespace XXZ.Step70.Volume
namespace Window
variable {n q b p a : ℕ} {w : Window n q b p a}
  {I : Type} {d : I → ℕ}

abbrev Edge (d : I → ℕ) := {x : Mark d // 0 < x.2.val}
abbrev Label (d : I → ℕ) := Index d (Edge d)

def prev (g : Edge d) : Mark d := ⟨g.val.1,⟨g.val.2.val-1,by have := g.val.2.isLt;omega⟩⟩
def front (hd : ∀ i, 0<d i) (i : I) : Mark d := ⟨i,⟨0,hd i⟩⟩
def back (hd : ∀ i, 0<d i) (i : I) : Mark d := ⟨i,⟨d i-1,by have := hd i;omega⟩⟩

theorem mark_ext {x y : Mark d} (hi : x.1=y.1) (hj : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  change i=j at hi
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext hj)

theorem prev_ne (g : Edge d) : prev g ≠ g.val := by
  intro he
  have hh := congrArg (fun x : Mark d => x.2.val) he
  change g.val.2.val-1=g.val.2.val at hh
  have := g.property
  omega

structure Arrangement (w : Window n q b p a) (d : I → ℕ) where
  positive : ∀ i, 0<d i
  member : Mark d ≃ Fin q
  edge : Edge d ≃ Fin p
  rows : Label d ≃ Fin (2*q)
  scale : ∀ g : Edge d, rows (.inl (.inl g))=w.pairs (.inl (.inl (edge g)))
  difference : ∀ g : Edge d, rows (.inr g.val)=w.pairs (.inl (.inr (edge g)))
  first : ∀ i, ∃ k, rows (.inr (front positive i))=w.pairs (.inr k) ∧
    w.enum (w.pairs (.inr k))=(member (front positive i),false)
  last : ∀ i, ∃ k, rows (.inl (.inr i))=w.pairs (.inr k) ∧
    w.enum (w.pairs (.inr k))=(member (back positive i),true)
  left : ∀ g : Edge d, w.enum (w.pairs (.inl (.inl (edge g))))=(member (prev g),true)
  right : ∀ g : Edge d, w.enum (w.pairs (.inl (.inr (edge g))))=(member g.val,false)
  gap : ∀ g : Edge d, w.γ (edge g)=2*(w.v (member (prev g))+w.η-w.v (member g.val))

namespace Arrangement
variable [DecidableEq I] (A : w.Arrangement d)

def posRow (x : Mark d) : Label d → ℂ :=
  Sum.elim (Sum.elim (fun g => if x.1=g.val.1 ∧ g.val.2.val≤x.2.val then -1 else 0)
    (fun i => if x.1=i then 1 else 0)) (fun _ => 0)
def position (x : Mark d) := (uj q).symm (.inl (A.member x))
def transfer (x : Mark d) := (uj q).symm (.inr (A.member x))

def write : Matrix (Fin (2*q)) (Label d) ℂ :=
  Matrix.of fun i => Sum.elim (fun k => posRow (A.member.symm k))
    (fun k => Pi.single (.inr (A.member.symm k)) 1) (uj q i)

def read : Matrix (Label d) (Fin (2*q)) ℂ := Matrix.of (Sum.elim
  (Sum.elim (fun g => Pi.single (A.position (prev g)) 1-Pi.single (A.position g.val) 1)
    (fun i => Pi.single (A.position (front A.positive i)) 1))
  (fun x => Pi.single (A.transfer x) 1))

theorem write_pos (x : Mark d) (j : Label d) : A.write (A.position x) j=posRow x j := by
  simp [write,position]

theorem write_t (x : Mark d) (j : Label d) :
    A.write (A.transfer x) j=if j=.inr x then 1 else 0 := by
  simp [write,transfer,Pi.single_apply]

theorem difference_pos (g : Edge d) (j : Label d) :
    posRow (prev g) j-posRow g.val j=if (.inl (.inl g):Label d)=j then 1 else 0 := by
  rcases j with (k|i)|x
  · simp only [posRow,prev,Sum.elim_inl,Sum.inl.injEq]
    by_cases h : g=k
    · subst k
      simp [show ¬ g.val.2.val≤g.val.2.val-1 by have := g.property;omega]
    have he : ¬ (g.val.1=k.val.1 ∧ g.val.2.val=k.val.2.val) :=
      fun hi => h (Subtype.ext (mark_ext hi.1 hi.2))
    have hh : (g.val.1=k.val.1 ∧ k.val.2.val≤g.val.2.val-1) ↔
        (g.val.1=k.val.1 ∧ k.val.2.val≤g.val.2.val) := by
      have := g.property
      constructor <;> rintro ⟨ha,hb⟩
      · exact ⟨ha,by omega⟩
      have he' : g.val.2.val≠k.val.2.val := fun h' => he ⟨ha,h'⟩
      exact ⟨ha,by omega⟩
    simp [hh,h]
  · by_cases hi : g.val.1=i <;> simp [posRow,prev,hi]
  simp [posRow]

theorem front_pos (hd : ∀ i, 0<d i) (i : I) (j : Label d) :
    posRow (front hd i) j=if (.inl (.inr i):Label d)=j then 1 else 0 := by
  rcases j with (g|k)|x
  · simp [posRow,front,g.property.ne']
  · by_cases hi : i=k <;> simp [posRow,front,hi]
  simp [posRow]

variable [Fintype I]

omit [Fintype I] in
theorem read_write : A.read*A.write=1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  rcases i with (g|k)|x
  · simp only [read,Matrix.of_apply,Sum.elim_inl,Pi.sub_apply,sub_mul,sum_sub_distrib]
    simp [Pi.single_apply,write_pos,difference_pos]
  · simp [read,Pi.single_apply,write_pos,front_pos]
  simp [read,Pi.single_apply,write_t,eq_comm]

omit [Fintype I] in
theorem bound_write : Entry A.write 1 := by
  intro i j
  rw [write,Matrix.of_apply]
  cases uj q i with
  | inl k =>
    rcases j with (g|l)|x <;> simp [posRow] <;> split <;> simp
  | inr k => simp [Pi.single_apply];split <;> simp

omit [Fintype I] [DecidableEq I] in
theorem bound_read : Entry A.read 1 := by
  intro i j
  rcases i with (g|l)|x
  · simp [read,Pi.single_apply];split <;> split <;> simp
  · simp [read,Pi.single_apply];split <;> simp
  simp [read,Pi.single_apply];split <;> simp

end Arrangement
end Window
end XXZ.Step70.Volume
end

/-! Step 70 determinant §4.1. On the output side the first
transfer row is the negative left endpoint. Each later transfer
row is the difference on the adjoining gap. Adding those rows
to the right endpoint leaves the total phase. -/
noncomputable section
open Complex Matrix Finset
namespace XXZ.Step70.Volume.Window.Arrangement
variable {n q b p a : ℕ} {w : Window n q b p a}
  {I : Type} [DecidableEq I] [Fintype I] {d : I → ℕ} (A : w.Arrangement d)

def phaseBlock (d : I → ℕ) : Matrix (Label d) (Label d) ℂ :=
  fromBlocks 0 (fromRows 0 (Matrix.of fun i x => if i=x.1 then 1 else 0)) 0 0

def unit (i : Label d) : ℂ := Sum.elim (fun _ => 1) (fun x => if x.2.val=0 then -1 else 1) i

def adjust : Matrix (Label d) (Fin (2*q)) ℂ :=
  ((1+phaseBlock d)*diagonal unit).submatrix id A.rows.symm

def restore : Matrix (Fin (2*q)) (Label d) ℂ :=
  (diagonal unit*(1-phaseBlock d)).submatrix A.rows.symm id

theorem unit_square : (diagonal unit : Matrix (Label d) (Label d) ℂ)*diagonal unit=1 := by
  rw [diagonal_mul_diagonal]
  have he : (fun i : Label d => unit i * unit i) = 1 := by
    funext i
    rcases i with i|x
    · simp [unit]
    simp [unit];split <;> simp
  rw [he,diagonal_one']

theorem phase_zero : phaseBlock d*phaseBlock d=0 := by
  simp [phaseBlock,fromBlocks_multiply]

theorem adjust_restore : A.adjust*A.restore=1 := by
  rw [adjust,restore,submatrix_mul_equiv,Matrix.mul_assoc,←Matrix.mul_assoc (diagonal unit),
      unit_square,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.add_mul,phase_zero,
      Matrix.one_mul,add_zero,add_sub_cancel_right,submatrix_id_id]

omit [DecidableEq I] [Fintype I] in
theorem unit_norm (j : Label d) : ‖unit j‖=1 := by
  rcases j with j|x
  · simp [unit]
  simp [unit];split <;> simp

omit [Fintype I] in
theorem plus_bound (i j : Label d) : ‖(1+phaseBlock d) i j‖ ≤ 1 := by
  rcases i with (g|k)|x <;> rcases j with (h|l)|y <;>
    simp [phaseBlock,Matrix.one_apply] <;> split <;> simp

omit [Fintype I] in
theorem minus_bound (i j : Label d) : ‖(1-phaseBlock d) i j‖ ≤ 1 := by
  rcases i with (g|k)|x <;> rcases j with (h|l)|y <;>
    simp [phaseBlock,Matrix.one_apply] <;> split <;> simp

theorem changes : Change A.adjust A.read A.write A.restore 1 := by
  refine ⟨A.read_write,A.adjust_restore,
    (Matrix.mul_eq_one_comm_of_equiv A.rows).mp A.adjust_restore,A.bound_write,?_,A.bound_read,?_⟩
  · intro i j
    rw [adjust,submatrix_apply,mul_diagonal,norm_mul,unit_norm,mul_one]
    exact plus_bound _ _
  intro i j
  rw [restore,submatrix_apply,diagonal_mul,norm_mul,unit_norm,one_mul]
  exact minus_bound _ _

theorem phase_action (z : Label d → ℂ) (i : I) :
    (phaseBlock d *ᵥ z) (.inl (.inr i)) = ∑ j : Fin (d i), z (.inr ⟨i,j⟩) := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,phaseBlock,fromBlocks_apply₁₁,
    Matrix.zero_apply,zero_mul,sum_const_zero,zero_add,fromBlocks_apply₁₂,fromRows_apply_inr,
    Matrix.of_apply,Fintype.sum_sigma]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simp
  intro k _ hk
  simp [Ne.symm hk]

theorem adjust_action (z : Fin (2*q) → ℂ) (j : Label d) :
    (A.adjust *ᵥ z) j = unit j*z (A.rows j) +
      (phaseBlock d *ᵥ fun k => unit k*z (A.rows k)) j := by
  rw [adjust,submatrix_mulVec_equiv,Equiv.symm_symm,←mulVec_mulVec,Matrix.add_mulVec,
    one_mulVec,funext (fun i => mulVec_diagonal unit (z ∘ A.rows) i)]
  rfl

theorem adjusts_position (z : Fin (2*q) → ℂ) (g : Edge d) :
    (A.adjust *ᵥ z) (.inl (.inl g)) = z (A.rows (.inl (.inl g))) := by
  rw [adjust_action]
  simp [unit,phaseBlock,fromBlocks_mulVec,fromRows_mulVec]

theorem adjusts_transfer (z : Fin (2*q) → ℂ) (x : Mark d) :
    (A.adjust *ᵥ z) (.inr x) = if x.2.val=0 then -z (A.rows (.inr x)) else z (A.rows (.inr x)) := by
  rw [adjust_action]
  simp [unit,phaseBlock,fromBlocks_mulVec,fromRows_mulVec]

theorem adjusts_phase (z : Fin (2*q) → ℂ) (i : I) :
    (A.adjust *ᵥ z) (.inl (.inr i)) = z (A.rows (.inl (.inr i))) +
      ∑ j : Fin (d i), (A.adjust *ᵥ z) (.inr ⟨i,j⟩) := by
  rw [adjust_action,phase_action]
  simp only [adjusts_transfer,unit,Sum.elim_inl,one_mul]
  congr 1
  exact sum_congr rfl fun j _ => by by_cases hj : j.val=0 <;> simp [hj]

theorem telescoping {m : ℕ} (hm : 0<m) (f g z : Fin m → ℂ)
    (h₀ : z ⟨0,hm⟩= -g ⟨0,hm⟩)
    (hh : ∀ i j : Fin m, i.val+1=j.val → z j=f i-g j) :
    f ⟨m-1,by omega⟩ + (∑ i, z i) = ∑ i, (f i-g i) := by
  cases m with
  | zero => omega
  | succ m =>
    have hi (i : Fin m) : z i.succ=f i.castSucc-g i.succ := hh _ _ rfl
    rw [sum_sub_distrib,Fin.sum_univ_succ z,Fin.sum_univ_castSucc f,Fin.sum_univ_succ g]
    change z 0= -g 0 at h₀
    simp only [hi,h₀,sum_sub_distrib]
    change f (Fin.last m) + _=_
    ring

end XXZ.Step70.Volume.Window.Arrangement
end

