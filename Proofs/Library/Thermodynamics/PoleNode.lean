import XXZ.PhaseFourPoleWeights

/-! Only one node can be closer than n⁻⁴. Its reduced denominator
diverges at an irrational limiting angle. -/
noncomputable section
open Filter Real Finset
open scoped Topology
namespace XXZ.Step70.Poles
open Arithmetic Arithmetic.Near PhaseThreeCount Step65.Angle
variable {s n : ℕ} {x : ℝ}
variable {p q : Index}

def gap (n : ℕ) : ℝ := (1/(n:ℝ)^2)^2

def close (n : ℕ) (x : ℝ) := (idx n).filter fun p => |x-pt p| < gap n

theorem mem (hp : p ∈ idx n) :
    2 ≤ p.1 ∧ p.1 ≤ n ∧ p.2 ∈ numerators p.1 :=
  ⟨(mem_Icc.mp (mem_sigma.mp hp).1).1,(mem_Icc.mp (mem_sigma.mp hp).1).2,(mem_sigma.mp hp).2⟩

theorem pt_grid (hp : p ∈ idx n) : pt p ∈ Shift.grid n := by
  obtain ⟨hs,h,hk⟩ := mem hp
  obtain ⟨a,b,c⟩ := valid hs hk
  exact mem_biUnion.mpr ⟨p.1,mem_range.mpr (by omega),
    mem_image.mpr ⟨p.2,mem_filter.mpr ⟨mem_Ico.mpr ⟨a,b⟩,c.symm⟩,rfl⟩⟩

theorem close_card (n : ℕ) (x : ℝ) : (close n x).card ≤ 1 := by
  refine card_le_one.mpr ?_
  rintro ⟨s,k⟩ hp ⟨t,l⟩ hq
  obtain ⟨hp,ha⟩ := mem_filter.mp hp
  obtain ⟨hq,hb⟩ := mem_filter.mp hq
  have he : pt ⟨s,k⟩ = pt ⟨t,l⟩ := by
    by_contra h
    have hh := separation (D:=range (n+1)) (R:=(n:ℝ))
      (fun _ hi => by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)) (pt_grid hp) (pt_grid hq) h
    have hu := abs_sub_le (pt ⟨s,k⟩) x (pt ⟨t,l⟩)
    rw [abs_sub_comm (pt ⟨s,k⟩) x] at hu
    unfold gap at *
    linarith [sq_nonneg (1/(n:ℝ)^2)]
  obtain ⟨rfl,rfl⟩ : s=t ∧ k=l :=
    Step65.Angle.unique (mem hp).1 (mem hp).2.2 (mem hq).1 (mem hq).2.2 he
  rfl

theorem pt_angle (hp : p ∈ idx n) :
    angleOf (pt p/2) = ((p.2:ℚ)/p.1:ℚ) := by
  obtain ⟨a,b,c⟩ := valid (mem hp).1 (mem hp).2.2
  have h : (p.2:ℝ)/p.1 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast b.le) (by positivity)⟩
  push_cast
  convert angleOf_point h using 2
  unfold pt Step65.Angle.node point
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0), ← mul_div_assoc,mul_comm (p.2:ℝ)]

end XXZ.Step70.Poles
