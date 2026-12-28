import XXZ.PhaseFourDetFixedIntervals
import XXZ.PhaseFourSiteJacLayout

noncomputable section
open Complex Finset
namespace XXZ.Step68.Selected
open Step70.Volume Step70.Volume.Series Step68.Shift
variable {d e : ℕ} {η t u φ ψ : ℂ}

/-! The endpoints of the product (7). Each term of the sum over
the shorter string contributes the two successive shifts m and m−2.
Their overlap gives multiplicity two in the interior. -/
def offset {d : ℕ} (x : Fin d) : ℂ := 2*(x.val:ℂ)+1-d

def order (d e : ℕ) (x : ℕ) : ℂ := d+e-2*(x:ℂ)

def border (f : ℂ → ℂ) (m : ℂ) :=
  f (-m)-f m+(f (-(m-2))-f (m-2))

def combined (f : ℂ → ℂ) (d e : ℕ) :=
  ∑ x : Fin d, ∑ y : Fin e, (f (offset x+offset y-2)-f (offset x+offset y+2))

theorem one_string (f : ℂ → ℂ) (d e : ℕ) (x : Fin d) :
    ∑ y : Fin e, (f (offset x+offset y-2)-f (offset x+offset y+2)) =
      (f (-order d e x.val)+f (2-order d e x.val)) -
        (f (2*e-order d e x.val)+f (2*e+2-order d e x.val)) := by
  let g (j : ℕ) := f (2*j-order d e x.val)+f (2*j+2-order d e x.val)
  calc
    _ = ∑ i : Fin e, (g i.val - g (i.val+1)) := by
      refine sum_congr rfl fun i _ => ?_
      dsimp only [g,order,offset]
      push_cast
      ring_nf
    _ = g 0-g e := by
      rw [Fin.sum_univ_eq_sum_range (fun j => g j - g (j+1)),Finset.sum_range_sub']
    _ = _ := by simp [g]

theorem reverse_val (x : Fin d) :
    ((Fin.revPerm x).val:ℂ)=(d:ℂ)-1-x.val := by
  have hh : (Fin.revPerm x).val + 1 + x.val=d := by
    rw [Fin.revPerm_apply,Fin.val_rev]
    omega
  have he : ((Fin.revPerm x).val:ℂ) + 1 + x.val=d := by exact_mod_cast hh
  linear_combination he

theorem reversed (x : Fin d) : offset (Fin.revPerm x) = -offset x := by
  rw [offset,offset,reverse_val]
  ring

theorem combine_endpoints (f : ℂ → ℂ) (d e : ℕ) :
    combined f d e=∑ x : Fin d, border f (order d e x.val) := by
  let a (x : Fin d) := f (-order d e x.val)+f (2-order d e x.val)
  let b (x : Fin d) := f (2*e-order d e x.val)+f (2*e+2-order d e x.val)
  rw [combined]
  simp only [one_string]
  change ∑ x, (a x-b x)=_
  rw [sum_sub_distrib,←Equiv.sum_comp Fin.revPerm b,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  dsimp only [a,b,border,order]
  rw [reverse_val]
  ring_nf

theorem combine_comm (f : ℂ → ℂ) (d e : ℕ) :
    combined f d e=combined f e d := by
  rw [combined,combined,sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [add_comm (offset x)]

theorem telescope (f : ℂ → ℂ) (d e : ℕ) :
    combined f d e=∑ x : Fin (min d e), border f (order d e x.val) := by
  rcases le_total d e with h|h
  · rw [min_eq_left h,combine_endpoints]
  rw [min_eq_right h,combine_comm,combine_endpoints]
  simp only [order,add_comm (e:ℂ) d]

end XXZ.Step68.Selected

end

noncomputable section
open Complex Finset
namespace XXZ.Step68.Selected
open Step70.Volume Step70.Volume.Series Step68.Shift
variable {d e : ℕ} {η t u φ ψ : ℂ}

/-! The derivative of X(w)=sinh²(w/2) produces the two hyperbolic
factors in the sum and the difference variables. -/
open Step70.Volume.Window

def value (w : ℂ) := cosh (w/2)/sinh (w/2)

theorem speed {v w : ℂ} (h : base v-base w ≠ 0) :
    -(sinh (2*w)/2)/(base v-base w) =
      (value (2*v+2*w)-value (2*v-2*w))/2 := by
  have hg : base v-base w = sinh (v-w)*sinh (v+w) := by
    rw [base,base,sinh_sub,sinh_add]
    linear_combination sinh w^2 * cosh_sq_sub_sinh_sq v - sinh v^2 * cosh_sq_sub_sinh_sq w
  rw [hg] at h ⊢
  rw [value,value,show (2*v+2*w)/2=v+w by ring,show (2*v-2*w)/2=v-w by ring]
  have hh := sinh_sub (v-w) (v+w)
  rw [show (v-w)-(v+w)=-(2*w) by ring,sinh_neg] at hh
  have h₁ := left_ne_zero_of_mul h
  have h₂ := right_ne_zero_of_mul h
  field_simp
  linear_combination hh

def summand (η t u φ ψ σ h : ℂ) :=
  σ/2*value (t+σ*u+(φ+σ*ψ)+h*η)

def interaction (η t u φ ψ : ℂ) (d e : ℕ) :=
  ∑ x : Fin (min d e),
    (border (summand η t u φ ψ 1) (order d e x.val) +
      border (summand η t u φ ψ (-1)) (order d e x.val))

theorem double_formula (η t u φ ψ : ℂ) (d e : ℕ)
    (h : ∀ x : Fin d, ∀ y : Fin e, ∀ a : Bool,
      z η (ideal η t φ d x) a - base (ideal η u ψ e y) ≠ 0) :
    double η t u φ ψ d e=interaction η t u φ ψ d e := by
  rw [interaction,sum_add_distrib,←telescope,←telescope,combined,combined,
    ←sum_add_distrib,double]
  refine sum_congr rfl fun x _ => ?_
  rw [←Equiv.sum_comp Fin.revPerm (fun y : Fin e =>
    summand η t u φ ψ (-1) (offset x + offset y - 2) -
    summand η t u φ ψ (-1) (offset x + offset y + 2)),←sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  have h₁ := h x y true
  have h₂ := h x y false
  simp only [z,ite_true,ite_false,Bool.false_eq_true] at h₁ h₂ ⊢
  rw [reversed]
  rw [←neg_sub_neg,←neg_div,speed h₂,←neg_div,speed h₁]
  dsimp only [summand,offset,ideal]
  ring_nf

end XXZ.Step68.Selected
