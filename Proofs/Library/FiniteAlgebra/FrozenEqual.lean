import XXZ.PhaseThreeFrozenSheet
import XXZ.PhaseThreeTangentPair
import XXZ.PhaseThreeAtSignSecantDefs

/-! Matching the leading data of two physical families requires no matching
of individual roots of the same multiplicity. -/
noncomputable section
open Polynomial Finset Filter Topology
namespace XXZ.Step61.Fixed.Anchor
open FusionPhysicalFrozenGrid (rowSize above)
open FusionPhysicalFrozenColumnRoots (marks)
open FusionPhysicalFrozenShift (height)
open FusionPhysicalFrozenRows (order layer)
open FusionPhysicalFrozenHoleCounts (level)
open Comparison

namespace RowDiff
variable {I : Type*} [Fintype I]

theorem order_succ (f : I → ℤ) (e : ℕ) :
    order f ((e+1:ℕ):ℤ) = order f e + above f e := by
  unfold order above
  rw [Nat.cast_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> omega

theorem above_step (f : I → ℤ) (e : ℕ) :
    above f e = above f (e+1:ℕ) + rowSize f (e+1:ℕ) := by
  unfold above rowSize
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> omega

theorem layer_eval {n : ℕ} {f : I → ℤ} {b : I → ℂ} (dat : FusionPhysicalFrozenAllColumns.Data n f b) (r : ℕ) (z : ℂ) :
    layer f b r z = z^(above f r)*(level f b r).eval z := by
  rw [FusionPhysicalFrozenGrid.splitLayer,ShapeData.left_one dat,one_mul,
    FusionPhysicalFrozenHoleCounts.ev]

end RowDiff

namespace Sheet
variable {n : ℕ} {p t : ℕ → Line n} (s : Sheet p) (s' : Sheet t)

theorem empty {e : ℕ} (he : 2*n ≤ e) : ∀ i, s.f i < (e:ℤ) := by
  have h := ShapeData.done s.data (s.total.trans_le he)
  intro i
  by_contra! hh
  have := (FusionPhysicalFrozenShift.height_iff (f:=s.f) _).mpr ⟨i,hh⟩
  omega

theorem no_marks {e : ℕ} (he : 2*n ≤ e) : marks s.f s.b e = 0 := by
  apply Multiset.eq_zero_of_forall_notMem
  intro x hx
  obtain ⟨i,hi,_⟩ := FusionPhysicalFrozenColumnRoots.member hx
  exact (s.empty he i).ne hi

theorem above_zero {e : ℕ} (he : 2*n ≤ e) : above s.f e = 0 := by
  unfold above
  exact sum_eq_zero fun i _ => ite_eq_right (s.empty he i).not_gt

theorem order_zero {e : ℕ} (he : 2*n ≤ e) : order s.f e = 0 := by
  rw [order,←s.balanced]
  exact sum_congr rfl fun i _ => min_eq_right (s.empty he i).le

theorem layer_one {e : ℕ} (he : 2*n ≤ e) (z : ℂ) : layer s.f s.b e z = 1 := by
  rw [RowDiff.layer_eval s.data,s.above_zero he,FusionPhysicalFrozenColumnRoots.of_marks,
    s.no_marks he]
  simp [FusionPhysicalFrozenColumnRoots.poly]

theorem same_marks (h : s.O = s'.O) (r : ℕ) :
    marks s.f s.b r = marks s'.f s'.b r := by
  by_cases hr : r < 2*n
  · have h₁ : ShapeData.O s.f s.b r = ShapeData.O s'.f s'.b r :=
      congrFun h ⟨r,hr⟩
    rw [ShapeData.split s.data,ShapeData.split s'.data,h₁]
    simpa using congrArg (· + ShapeData.O s'.f s'.b r) (same_marks h (r+2))
  · rw [s.no_marks (not_lt.mp hr),s'.no_marks (not_lt.mp hr)]
termination_by 2*n-r

theorem same_above (h : s.O = s'.O) (r : ℕ) : above s.f r = above s'.f r := by
  by_cases hr : r < 2*n
  · have h₁ := congrArg Multiset.card (s.same_marks s' h (r+1))
    simp only [ShapeData.count] at h₁
    rw [RowDiff.above_step, RowDiff.above_step s'.f,h₁,same_above h (r+1)]
  · rw [s.above_zero (not_lt.mp hr),s'.above_zero (not_lt.mp hr)]
termination_by 2*n-r

theorem same_order (h : s.O = s'.O) (r : ℕ) : order s.f r = order s'.f r := by
  by_cases hr : r < 2*n
  · have h₁ := same_order h (r+1)
    rw [RowDiff.order_succ, RowDiff.order_succ, s.same_above s' h] at h₁
    exact add_right_cancel h₁
  · rw [s.order_zero (not_lt.mp hr),s'.order_zero (not_lt.mp hr)]
termination_by 2*n-r

theorem same_layer (h : s.O = s'.O) (r : ℕ) (z : ℂ) :
    layer s.f s.b r z = layer s'.f s'.b r z := by
  rw [RowDiff.layer_eval s.data,RowDiff.layer_eval s'.data,s.same_above s' h,
    FusionPhysicalFrozenColumnRoots.of_marks,FusionPhysicalFrozenColumnRoots.of_marks,
    s.same_marks s' h]

theorem atShift_limit (r : ℕ) (z : ℂ) :
    Tendsto (fun i => RowDiff.atShift (p i) s.f r z) atTop (𝓝 (layer s.f s.b r z)) :=
  FusionPhysicalFrozenRows.eval s.germ (Eventually.of_forall fun i => (p i).q_ne) s.small
    r tendsto_const_nhds

theorem second_limit (h : s.O = s'.O) (r : ℕ) (z : ℂ) :
    Tendsto (fun i => RowDiff.atShift (t i) s.f r z) atTop (𝓝 (layer s.f s.b r z)) := by
  rw [s.same_layer s' h]
  simp only [RowDiff.atShift, s.same_order s' h]
  exact s'.atShift_limit r z

end Sheet
end XXZ.Step61.Fixed.Anchor

