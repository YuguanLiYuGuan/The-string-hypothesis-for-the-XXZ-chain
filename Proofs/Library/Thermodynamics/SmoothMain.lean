import XXZ.PhaseFourSmoothSite
import XXZ.PhaseFourSiteJacLayout

/-! Step 70, assignment §6. At the same physical angle a, keep all
roots outside one string. Inside it evaluate at the exact grid. -/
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

def pos (t : Contour.Extension α) (a x : ℝ) (j : ℕ) :=
  (x:ℂ) + offset t a (j+1)

def others (A : w.Arrangement d) (i : ι) :=
  univ.filter (fun j => (A.member.symm j).1 ≠ i)

def force (A : w.Arrangement d) (i : ι) (N : ℕ) (v η : ℂ) (e : Bool) :=
  let h := if e then η else -η
  extensive N (v+h) - (∑ j, scatter (v+2*h) (w.r j)) -
    ∑ j ∈ others A i, scatter (v+2*h) (w.root j)

def ideal (A : w.Arrangement d) (i : ι) (t : Contour.Extension α) (a x : ℝ) :=
  ∑ j : Fin t.u, (force A i n (pos t a x j.val) (atAngle a) true -
    force A i n (pos t a x j.val) (atAngle a) false)

theorem pos_expr (j : ℕ) :
    pos t a x j = x + (Real.pi:ℂ)*t.m*I +
      (2*(j:ℂ)+1-t.u)*atAngle a := by
  unfold pos offset theta evalAngle atAngle
  push_cast
  ring


end XXZ.Step70.Smooth
end
