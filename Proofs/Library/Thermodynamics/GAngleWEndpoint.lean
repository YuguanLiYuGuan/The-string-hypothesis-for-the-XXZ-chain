import XXZ.PhaseFourGAngleWIdentity

/-! Step 69, step69_sum_alt.md §3. The term with the moment is the
algebraic coefficient of the formal derivative. Taking the two
differences first leaves only the four endpoints. -/
noncomputable section
open Real Set
namespace XXZ.Step70.Angles
namespace StringAngles

theorem members_shift (u : ℕ) (F : ℝ → ℝ) (y : ℝ) :
    members u (fun x => slope F (x+y)) = F (u+y) - F (-(u:ℝ)+y) := by
  let g (x : ℝ) := F (x+y)
  have h : (fun x => slope F (x+y)) = slope g := by
    ext x
    unfold slope g
    rw [show x+y+1 = x+1+y by ring,show x+y-1 = x-1+y by ring]
  rw [h,members_slope]

theorem members_shift_left (u : ℕ) (F : ℝ → ℝ) (x : ℝ) :
    members u (fun y => slope F (x+y)) = F (x+u) - F (x-u) := by
  simp_rw [add_comm x _,members_shift,add_comm (u:ℝ) x,
    show -(u:ℝ)+x = x-u by ring]

theorem ends_even {F : ℝ → ℝ} (he : ∀ x, F (-x) = F x) (x : ℝ) :
    ends F (-x) = ends F x := by
  rw [ends,ends,show -x+1 = -(x-1) by ring,show -x-1 = -(x+1) by ring,he,he,add_comm]

theorem slope_odd {F : ℝ → ℝ} (he : ∀ x, F (-x) = F x) (x : ℝ) :
    slope F (-x) = -slope F x := by
  rw [slope,slope,show -x+1 = -(x-1) by ring,show -x-1 = -(x+1) by ring,he,he,neg_sub]

theorem ends_moment_odd {F : ℝ → ℝ} (he : ∀ x, F (-x) = F x) (x : ℝ) :
    ends (moment F) (-x) = -ends (moment F) x := by
  unfold ends moment
  rw [show -x+1 = -(x-1) by ring,show -x-1 = -(x+1) by ring,he,he]
  ring

theorem members_difference {F : ℝ → ℝ} (ho : ∀ x, F (-x) = -F x) (u : ℕ) (v : ℝ) :
    members u (fun x => F (x+v) - F (x-v)) = 2 * members u (fun x => F (x+v)) := by
  have h (x : ℝ) : F (-x-v) = -F (x+v) := by rw [show -x-v = -(x+v) by ring,ho]
  rw [members_sub,← members_reflect u (fun x => F (x-v))]
  simp only [h,members,Finset.sum_neg_distrib]
  ring

theorem interaction_eq (F : ℝ → ℝ) (x y : ℝ) :
    interaction F x y = slope (ends (moment F)) (x+y)/4 - slope (slope F) (x+y)/2 := by
  unfold interaction slope ends moment
  rw [show x+y+1+1 = x+y+2 by ring,show x+y+1-1 = x+y by ring,
    show x+y-1+1 = x+y by ring,show x+y-1-1 = x+y-2 by ring]
  ring

theorem W_eq_endpoints {F : ℝ → ℝ} (he : ∀ x, F (-x) = F x) (u v : ℕ) :
    W u v F = members u (fun x => ends (moment F) (x+v))/2 -
      (F (u+(v:ℝ)) - F (u-(v:ℝ))) := by
  have h (G : ℝ → ℝ) (ho : ∀ x, G (-x) = -G x) :
      members u (fun x => members v (fun y => slope G (x+y))) =
        2 * members u (fun x => G (x+v)) := by
    simp_rw [members_shift_left]
    exact members_difference ho u v
  simp only [W,interaction_eq,members_sub,members_div,
    h _ (ends_moment_odd he),h _ (slope_odd he)]
  rw [members_shift,show -(u:ℝ)+(v:ℝ) = -(u-(v:ℝ)) by ring,he]
  ring

end StringAngles
end XXZ.Step70.Angles
