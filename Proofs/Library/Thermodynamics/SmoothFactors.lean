import XXZ.PhaseFourSmoothQuotient
import XXZ.PhaseFourGAngleWeakLower
import XXZ.PhaseFourSmoothUniform
import XXZ.PhaseFourGAngleWeakArrangement

/-! Identify the exact active coordinates inside Q, without choosing
an ordering of all its roots. -/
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
open Harmonic Angles.Contour
attribute [local instance] XXZ.Step70.Harmonic.period

open Step68.Shift Angles.Contour.Extension
variable {A : w.Arrangement d} {P : Polynomial ℂ}

def slot (m : ι) (hl : d m = t.u) (j : Fin t.u) : Mark d :=
  ⟨m,finCongr hl.symm j⟩

theorem member_product (A : w.Arrangement d) (m : ι) (hl : d m=t.u) (f : Fin q → ℂ) :
    ∏ j, f j = (∏ j, f (A.member (slot m hl j))) * ∏ j ∈ others A m, f j := by
  rw [others,←prod_filter_mul_prod_filter_not (s:=univ) (p:=fun j => (A.member.symm j).1=m) f]
  simp only [ne_eq]
  congr 1
  symm
  apply prod_bij (fun j _ => A.member (slot m hl j))
  · intro j _
    simp [slot]
  · intro j _ k _ he
    have hu := congrArg (fun y : Mark d => y.2.val) (A.member.injective he)
    exact Fin.ext hu
  · intro j hj
    obtain ⟨⟨m',k⟩,rfl⟩ := A.member.surjective j
    simp only [mem_filter,Equiv.symm_apply_apply] at hj
    obtain ⟨_,rfl⟩ := hj
    exact ⟨finCongr hl k,mem_univ _,congrArg A.member (mark_ext rfl rfl)⟩
  · exact fun _ _ => rfl

theorem split_factors (A : w.Arrangement d) (m : ι) (hl : d m=t.u)
    (h : P = w.Q₀*block w.v) :
    Factors A m P (fun j => w.root (A.member (slot m hl j))) := by
  intro z
  rw [h,Polynomial.eval_mul,Q₀,monicProduct,block]
  simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  change _ * (∏ i, (z-w.root i)) = _
  rw [member_product A m hl (fun i => z-w.root i),mul_left_comm]

variable {k : ℕ} {Z : ℕ → Finset ℝ} {hα : α ∈ Ioo (0:ℝ) 1} {hi : Irrational α}
  {y : StringIndex k Z}

theorem correct_size (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (i : StringIndex k Z) :
    stringSize (ordinaryRow α) i = (atRow hα hi i.1).u :=
  (atRow_data hα hi i.1).1.symm

theorem offset_row (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (a : ℝ) (i j : ℕ) :
    offset (atRow hα hi i) a (j+1) = ((ordinaryRow α i).member a j:ℂ)*Complex.I := by
  rw [offset_angle,Nat.add_comm (j+1)]
  exact congrArg (fun u : ℝ => (u:ℂ)*Complex.I) (vertex_member hα hi i j a)

theorem pos_row (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (a : ℝ) (i : StringIndex k Z)
    (j : Fin (atRow hα hi i.1).u) :
    pos (atRow hα hi i.1) a i.2.val j.val =
      Angles.Potential.ideal a (slot i (correct_size hα hi i) j) := by
  rw [pos,offset_row]
  rfl


end XXZ.Step70.Smooth
end
