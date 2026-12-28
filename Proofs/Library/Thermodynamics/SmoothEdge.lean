import XXZ.PhaseFourSmoothMain

/-! The logarithmic derivative of all factors outside the given
string telescopes. Four corners remain, including both removals. -/
noncomputable section
open Filter Set Complex
open scoped Topology
namespace XXZ.Step70.Smooth
open Angles.Phase

open Finset Angles Angles.Assignment Angles.Potential Step65.Ray
variable {α a x : ℝ} {t : Contour.Extension α} {n i : ℕ} 
open Volume Volume.Window
variable {q b p f : ℕ} {w : Window n q b p f}
  {ι : Type} [DecidableEq ι] {d : ι → ℕ}


def outer (A : w.Arrangement d) (i : ι) (v : ℂ) :=
  (∑ j, scatter v (w.r j)) + ∑ j ∈ others A i, scatter v (w.root j)

def full (A : w.Arrangement d) (i : ι) (v : ℂ) :=
  pieces univ w.r v * pieces (others A i) w.root v

def Good (A : w.Arrangement d) (i : ι) (v : ℂ) : Prop :=
  (∀ j, X v ≠ w.r j) ∧ ∀ j ∈ others A i, X v ≠ w.root j

variable {A : w.Arrangement d} {m : ι} {V : ℂ}

theorem full_reg (h : Good A m (x+V)) : Angles.Phase.Regular (full A m V) x :=
  (pieces_reg (s:=univ) (fun j _ => h.1 j)).mul (pieces_reg h.2)

theorem full_log (h : Good A m (x+V)) :
    logDeriv (full A m V) x = outer A m (x+V) := by
  have h₀ := pieces_reg (s:=univ) (v:=V) (x:=x) (r:=w.r) (fun j _ => h.1 j)
  have h₁ := pieces_reg h.2
  rw [full,logDeriv_mul _ h₀.ne h₁.ne h₀.diff h₁.diff,
    pieces_eval (s:=univ) (r:=w.r) (v:=V) (x:=x) (fun j _ => h.1 j),pieces_eval h.2]
  rfl

theorem force_right (j : ℕ) :
    force A m n (pos t a x j) (atAngle a) true =
      extensive n (x+theta t a (j+1)) - outer A m (x+offset t a (j+2)) := by
  simp only [force,outer,ite_true,pos,offset_step (j+1)]
  rw [show (x:ℂ)+offset t a (j+1)+atAngle a = x+theta t a (j+1) by unfold offset;ring,
    ←add_assoc (x:ℂ),sub_add_eq_sub_sub]

theorem force_left (j : ℕ) :
    force A m n (pos t a x j) (atAngle a) false =
      extensive n (x+theta t a j) - outer A m (x+offset t a j) := by
  simp only [force,outer,ite_false,Bool.false_eq_true,pos,offset_step j]
  rw [show (x:ℂ)+(offset t a j+2*atAngle a)+ -atAngle a = x+theta t a j by unfold offset;ring,
    show (x:ℂ)+(offset t a j+2*atAngle a)+2*(-atAngle a) = x+offset t a j by ring,
    sub_add_eq_sub_sub]

theorem ideal_eq :
    ideal A m t a x =
      extensive n (x+theta t a t.u) - extensive n (x+theta t a 0) -
        (outer A m (x+offset t a t.u) + outer A m (x+offset t a (t.u+1)) -
         outer A m (x+offset t a 0) - outer A m (x+offset t a 1)) := by
  let c (i : ℕ) := extensive n (x+theta t a i)
  let r (i : ℕ) := outer A m (x+offset t a i)
  calc
    _ = ∑ j : Fin t.u, ((c (j.val+1)-c j.val)-(r (j.val+2)-r j.val)) := by
      unfold ideal
      exact sum_congr rfl fun j _ => by rw [force_right,force_left]; unfold c r; ring
    _ = _ := by
      rw [sum_sub_distrib,Fin.sum_univ_eq_sum_range (fun j => c (j+1)-c j),
        sum_range_sub,Fin.sum_univ_eq_sum_range (fun j => r (j+2)-r j),corners]

end XXZ.Step70.Smooth
end
