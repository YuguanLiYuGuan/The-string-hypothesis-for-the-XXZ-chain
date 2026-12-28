import XXZ.PhaseFourGAngleAssignmentBooking

/-! Step 70, step70_assignment.md §5. Any unassigned root is close
to at most one center of a fixed target row. The estimate depends on
the target row and not on how many auxiliary rows were used. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace XXZ.Step70.Angles.Booking

variable {ι κ : Type*} {I : Finset ι} {J : Finset κ} {x : ι → ℝ} {y : κ → ℝ}
    {C : ℝ} {n : ℕ}

theorem unique_target (hs : Spaced I (fun _ => ()) x (n*C))
    (hc : 0 ≤ C) (hn : 4*C < n) {a : ℝ} {i j : ι} (hi : i ∈ I) (hj : j ∈ I)
    (h1 : |x i-a| ≤ 2/(n:ℝ)^2) (h2 : |x j-a| ≤ 2/(n:ℝ)^2) : i=j := by
  have hp : 0 < (n:ℝ) := by linarith
  by_contra hne
  have hu := hs i hi j hj rfl hne
  have hv : |x i-x j| ≤ 4/(n:ℝ)^2 := by
    have ht := abs_sub_le (x i) a (x j)
    rw [abs_sub_comm a (x j)] at ht
    exact (ht.trans (add_le_add h1 h2)).trans_eq (by ring)
  have ht := hu.trans (mul_le_mul_of_nonneg_left hv (by positivity))
  have hb : (n:ℝ)*C*(4/(n:ℝ)^2) < 1 := by
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left hn hp]
  exact hb.not_ge ht

theorem hits_le_residual (hs : Spaced I (fun _ => ()) x (n*C))
    (hc : 0 ≤ C) (hn : 4*C < n) :
    (hits I J x y n).card ≤ J.card := by
  classical
  let U := hits I J x y n
  have hw (i : ↑U) : ∃ j ∈ J, |x i-y j| ≤ 2/(n:ℝ)^2 :=
    (Finset.mem_filter.mp i.property).2
  choose w hw hd using hw
  have hinj : Function.Injective (fun i : ↑U => (⟨w i,hw i⟩ : ↑J)) := by
    intro i j he
    have hu : w i = w j := congrArg Subtype.val he
    refine Subtype.ext (unique_target hs hc hn (Finset.mem_filter.mp i.property).1
      (Finset.mem_filter.mp j.property).1 (hd i) ?_)
    rw [hu]
    exact hd j
  simpa only [Fintype.card_coe,U] using Fintype.card_le_of_injective _ hinj

theorem residual_limit {A B : ℕ → Type*} {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {I : ∀ i, Finset (A i)} {J : ∀ i, Finset (B i)}
    {x : ∀ i, A i → ℝ} (y : ∀ i, B i → ℝ) (hc : 0 ≤ C)
    (hs : ∀ᶠ i in atTop, Spaced (I i) (fun _ => ()) (x i) (m i*C))
    (hr : Tendsto (fun i => ((J i).card:ℝ)/m i) atTop (𝓝 0)) :
    Tendsto (fun i => ((hits (I i) (J i) (x i) (y i) (m i)).card:ℝ)/m i) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hr
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hm
  filter_upwards [hs,ht.eventually (eventually_gt_atTop (4*C))] with i h1 h2
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hits_le_residual h1 hc h2)) (Nat.cast_nonneg _)

end XXZ.Step70.Angles.Booking

namespace XXZ.Step70.Angles

/-- Extend the zero-based member index to the two external neighbors. -/
def Pair.extendedAngle (p : Pair) (α : ℝ) (i : ℤ) : CircleAngle :=
  ((p.phase α + (2*(i:ℝ)+1-p.rowLength α)*(π*α) : ℝ) : CircleAngle)

theorem Pair.extendedAngle_nat (p : Pair) (α : ℝ) (i : ℕ) :
    p.extendedAngle α i = p.angle α i := by
  simp [extendedAngle,angle]

def angleShift (i j : ℤ) (α : ℝ) : CircleAngle :=
  (((2*π)*((i-j:ℤ):ℝ)*α:ℝ) : CircleAngle)

theorem Pair.extendedAngle_sub (p : Pair) (α : ℝ) (i j : ℤ) :
    p.extendedAngle α i - p.extendedAngle α j = angleShift i j α := by
  rw [extendedAngle,extendedAngle,← AddCircle.coe_sub,angleShift]
  congr 1
  push_cast
  ring

theorem angleShift_ne_zero {α : ℝ} (hi : Irrational α) {i j : ℤ} (hne : i ≠ j) :
    angleShift i j α ≠ 0 := by
  intro h
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (2*π)).mp h
  apply sub_ne_zero.mpr hne
  apply Contour.irr_linear hi (n:=k)
  apply mul_left_cancel₀ (show 2*π ≠ 0 by positivity)
  rw [zsmul_eq_mul] at hk
  linarith

theorem external_separation {α : ℝ} (hi : Irrational α) {β : ℕ → ℝ}
    (hβ : Tendsto β atTop (𝓝 α)) (J : Finset ℤ) :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ p : Pair,
      10/(n:ℝ)^4 < dist (p.extendedAngle (β n) i) (p.extendedAngle (β n) j) := by
  refine (eventually_all_finset J).mpr fun i _ => ?_
  refine (eventually_all_finset J).mpr fun j _ => ?_
  by_cases he : i=j
  · exact Eventually.of_forall fun _ h => (h he).elim
  have h0 : Tendsto (fun n : ℕ => 10/(n:ℝ)^4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (α:=ℝ) (by norm_num : (4:ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  have hs : Continuous (angleShift i j) := by unfold angleShift; fun_prop
  have ht := (hs.continuousAt.tendsto.comp hβ).norm
  filter_upwards [h0.eventually_lt ht (norm_pos_iff.mpr (angleShift_ne_zero hi he))] with n hn _ p
  rw [dist_eq_norm,Pair.extendedAngle_sub]
  exact hn

end XXZ.Step70.Angles
