import StringsIX.RatDifferentShape
import XXZ.PhaseFourGAngleCylinder

/-! Use the existing subtraction algorithm of Step 70.
The dimension d of the current row is the sum of lengths at the
next step. This works whether or not the remainders switch order. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
namespace Plane
open XXZ.Step70.Angles
variable {α : ℝ}

def other (p : Pair) (α : ℝ) := if p.b α < p.a α then p.v else p.u

def current (p : Pair) (α : ℝ) (hn : c ≠ 0) : Shape where
  u := p.rowLength α
  v := other p α
  hu := by unfold Pair.rowLength; split;exact p.hu;exact p.hv
  hv := by unfold other; split;exact p.hv;exact p.hu
  phase := p.phase α
  scale := c
  hscale := hn

theorem dim (p : Pair) (hi : Irrational α) (hn : c ≠ 0) :
    (current p α hn).d = (p.advance α).u + (p.advance α).v := by
  rcases lt_or_gt_of_ne (p.no_tie hi) with h | h
  · simp only [Shape.d,Shape.D,current,Pair.rowLength,other,Pair.advance,Pair.right,
      ite_eq_right (not_lt.mpr h.le),ite_eq_left h]
    omega
  simp only [Shape.d,Shape.D,current,Pair.rowLength,other,Pair.advance,Pair.left,ite_eq_left h]

variable {c₀ : ℕ → ℂ}

def row (α : ℝ) (hn : ∀ j, c₀ j ≠ 0) (j : ℕ) := current (state α j) α (hn j)

theorem increasing (hi : Irrational α) (hn : ∀ j, c₀ j ≠ 0) :
    StrictMono (fun j => (row α hn j).d) := by
  apply strictMono_nat_of_lt_succ
  intro j
  change (current (state α j) α (hn j)).d < (current (state α (j+1)) α (hn (j+1))).d
  rw [dim _ hi,dim _ hi]
  exact (state α (j+1)).advance_size ((state α (j+1)).no_tie hi)

theorem phase (α : ℝ) (hn : ∀ j, c₀ j ≠ 0) (j : ℕ) :
    ∃ m : ℤ, (row α hn j).phase = m * Real.pi := by
  change ∃ m : ℤ, (state α j).phase α = m * Real.pi
  unfold Pair.phase
  split
  · exact ⟨1-(state α j).m,by push_cast;ring⟩
  exact ⟨1-(state α j).n,by push_cast;ring⟩

theorem initial (ha : α < 1/2) (hn : ∀ j, c₀ j ≠ 0) :
    row α hn 0 = ⟨1,1,by decide,by decide,0,c₀ 0,hn 0⟩ := by
  have h : α < 1-α := by linarith
  simp [row,state,current,Pair.start,Pair.rowLength,other,Pair.phase,Pair.a,Pair.b,h]

end Plane

#print axioms XXZ.AnnalsGibbs.Distinct.Plane.dim
#print axioms XXZ.AnnalsGibbs.Distinct.Plane.increasing
#print axioms XXZ.AnnalsGibbs.Distinct.Plane.phase
#print axioms XXZ.AnnalsGibbs.Distinct.Plane.initial
end XXZ.AnnalsGibbs.Distinct
end
