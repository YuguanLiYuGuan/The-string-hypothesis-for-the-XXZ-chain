import XXZ.PhaseFourGAngleCylinder

/-! Step 70 §5.1. Near an irrational angle the first n subtractions, including
the integer data and orientations, are unchanged. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace XXZ.Step70.Angles

variable {α : ℝ}

theorem Pair.eventually_same (p : Pair) (hi : Irrational α) :
    ∀ᶠ β in 𝓝 α, p.advance β = p.advance α ∧ p.rowLength β = p.rowLength α ∧
      p.phase β = p.phase α := by
  have ha : Continuous p.a := by unfold Pair.a; fun_prop
  have hb : Continuous p.b := by unfold Pair.b; fun_prop
  rcases lt_or_gt_of_ne (p.no_tie hi) with h | h
  · filter_upwards [ha.continuousAt.eventually_lt hb.continuousAt h] with β hβ
    simp only [Pair.advance,Pair.rowLength,Pair.phase,ite_eq_right (not_lt.mpr h.le),
      ite_eq_right (not_lt.mpr hβ.le),ite_eq_left h,ite_eq_left hβ,and_self]
  · filter_upwards [hb.continuousAt.eventually_lt ha.continuousAt h] with β hβ
    simp only [Pair.advance,Pair.rowLength,Pair.phase,ite_eq_left h,ite_eq_left hβ,and_self]

theorem state_eventually_same (hi : Irrational α) (n : ℕ) :
    ∀ᶠ β in 𝓝 α, state β n = state α n := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    filter_upwards [ih,(state α n).eventually_same hi] with β hβ he
    rw [state,hβ,he.1,state]

theorem rowLength_eventually_same (hi : Irrational α) (n : ℕ) :
    ∀ᶠ β in 𝓝 α, (state β n).rowLength β = (state α n).rowLength α := by
  filter_upwards [state_eventually_same hi n,(state α n).eventually_same hi] with β hβ he
  rw [hβ,he.2.1]

theorem angle_continuousAt (hi : Irrational α) (n i : ℕ) :
    ContinuousAt (fun β => (state β n).angle β i) α := by
  let p := state α n
  let f (β : ℝ) := p.phase α + (2*(i:ℝ)+1-p.rowLength α)*(π*β)
  have hc : Continuous f := by unfold f; fun_prop
  have h := ((AddCircle.continuous_mk' (2*π)).comp hc).continuousAt (x:=α)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [state_eventually_same hi n,(state α n).eventually_same hi] with β hβ he
  rw [hβ,Pair.angle,he.2.1,he.2.2]
  rfl

theorem densityKernel_continuousAt {A : ℝ → ℝ} (hc : ContinuousAt A α)
    (hA : |A α| < 1) (x : ℝ) : ContinuousAt (fun β => densityKernel (A β) x) α := by
  have h := densityKernel_denom hA x
  unfold densityKernel
  have hd : ContinuousAt (fun β => π*A β) α := hc.const_mul π
  exact (continuous_sin.continuousAt.comp hd).div
    (continuousAt_const.mul (continuousAt_const.add (continuous_cos.continuousAt.comp hd)))
    (mul_pos Real.two_pi_pos h).ne'

theorem stringDensity_continuousAt {A B : ℝ → ℝ} (u v : ℕ)
    (ha : ContinuousAt A α) (hb : ContinuousAt B α) (hA : A α < 1)
    (hB : 0 < B α) (h : B α < A α) (x : ℝ) :
    ContinuousAt (fun β => stringDensity u v (A β) (B β) x) α := by
  have hc := densityKernel_continuousAt ha (show |A α| < 1 by rwa [abs_of_pos (hB.trans h)]) x
  have hd := densityKernel_continuousAt (ha.sub (hb.const_mul 2))
    (show |A α-2*B α| < 1 by exact abs_lt.mpr ⟨by linarith,by linarith⟩) x
  exact continuousAt_const.mul ((hc.div_const _).sub (hd.div_const _))

theorem rowDensity_continuousAt (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (n : ℕ) (x : ℝ) :
    ContinuousAt (fun β => (state β n).rowDensity β x) α := by
  let p := state α n
  have hp : p.Active α := state_active hα n
  have ha : Continuous p.a := by unfold Pair.a; fun_prop
  have hb : Continuous p.b := by unfold Pair.b; fun_prop
  rcases lt_or_gt_of_ne (p.no_tie hi) with h | h
  · apply (stringDensity_continuousAt p.v p.u hb.continuousAt ha.continuousAt
      hp.2.2 hp.1.1 h x).congr_of_eventuallyEq
    filter_upwards [state_eventually_same hi n,
      ha.continuousAt.eventually_lt hb.continuousAt h] with β he ht
    rw [show state β n = p from he,Pair.rowDensity,ite_eq_right (not_lt.mpr ht.le),ite_eq_left ht]
  · apply (stringDensity_continuousAt p.u p.v ha.continuousAt hb.continuousAt
      hp.1.2 hp.2.1 h x).congr_of_eventuallyEq
    filter_upwards [state_eventually_same hi n,
      hb.continuousAt.eventually_lt ha.continuousAt h] with β he ht
    rw [show state β n = p from he,Pair.rowDensity,ite_eq_left ht]

end XXZ.Step70.Angles
