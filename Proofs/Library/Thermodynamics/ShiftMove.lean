import XXZ.PhaseFourShiftLog
import XXZ.PhaseFourShiftChoose
import XXZ.PhaseFourMoving
import XXZ.PhaseThreeNearSigma

/-! Step 70, determinant §1. The cost on the original, possibly
rational, sequence tends to zero. -/
noncomputable section
open Filter Real Set
open scoped Topology
namespace XXZ.Step70.Shift
open Arithmetic Arithmetic.Near Step37
variable {n : ℕ} {x y ε : ℝ}

open Angles
variable {u : ℕ → ℝ} {j : ℕ → ℕ}

theorem separation {C : ℝ} (hC : ∀ᶠ n in atTop, IntervalEstimate n C)
    (hx : x ∈ Ioo (-2:ℝ) 2) (hj : Tendsto j atTop atTop) (hu : Tendsto u atTop (𝓝 x)) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ i in atTop, ∀ z ∈ zeros (j i),
      exp (-(b*j i)) ≤ ‖(u i:ℂ)-z‖ := by
  have hp : 0 < sigma x := sqrt_pos.2 (by nlinarith [hx.1,hx.2])
  have ht : Tendsto (fun i => sigma (u i)) atTop (𝓝 (sigma x)) :=
    (show Continuous sigma by unfold sigma;fun_prop).continuousAt.tendsto.comp hu
  have hc := (((tendsto_const_nhds (x:=(1:ℝ))).div ht hp.ne').log
    (div_pos one_pos hp).ne').const_add 1
  let a := C * (1 + log (1 / sigma x))
  refine ⟨|a|+1, by positivity, ?_⟩
  filter_upwards [hj.eventually hC,hu.eventually (Ioo_mem_nhds hx.1 hx.2),
    (hc.const_mul C).eventually (gt_mem_nhds (show a < |a|+1 by linarith [le_abs_self a]))]
    with i hi hm h
  intro z hz
  apply le_trans _ (hi (u i) hm.1 hm.2 z hz)
  rw [exp_le_exp,neg_le_neg_iff,mul_right_comm C]
  exact mul_le_mul_of_nonneg_right (le_of_lt h) (Nat.cast_nonneg _)

/-- Only angles avoiding the finite grid, with any fixed
exponential separation, need be tested. -/
def ShiftedLimit : Prop := ∀ a ∈ Ioo (0:ℝ) 1, Irrational a →
  ∀ j : ℕ → ℕ, Tendsto j atTop atTop → ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 a) →
  (∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, u i ∈ Ioo (0:ℝ) 1 ∧ Irrational (u i) ∧
    Avoids (j i) (exp (-(c*j i))) (2*point (u i))) →
  Tendsto (fun i => Gfinite (j i) (u i)) atTop (𝓝 (G a))

theorem moving {C : ℝ} (hC : ∀ᶠ n in atTop, IntervalEstimate n C)
    (h : ShiftedLimit) : MovingIrrational := by
  intro a ha hi j hj u hu
  have hx : 2*point a ∈ Ioo (-2:ℝ) 2 := by
    constructor <;> linarith [(point_mem ha).1,(point_mem ha).2]
  have hv := (((show Continuous point by unfold point;fun_prop).tendsto a).comp hu).const_mul 2
  obtain ⟨b,hb,hs⟩ := separation hC hx hj hv
  obtain ⟨v,ht,hw⟩ := choose_angle hb hx hj hv
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),angleOf_point (Ioo_subset_Icc_self ha)] at ht
  have h₁ := h a ha hi j hj v ht ⟨b+1, by linarith, hw.mono fun _ h' =>
    ⟨h'.1,h'.2.1,h'.2.2.2⟩⟩
  have h₂ := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.comp hj)
  have he : Tendsto (fun i => 3 * exp (-(j i:ℝ))) atTop (𝓝 0) := by
    simpa using h₂.const_mul 3
  have h₃ : Tendsto (fun i => Gfinite (j i) (u i)-Gfinite (j i) (v i)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a:=fun i => 16*(3*exp (-(j i:ℝ)))) ?_ (by simpa using he.const_mul 16)
    filter_upwards [hs,hw,he.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
      hj.eventually (eventually_ge_atTop 2)] with i hs' hw' he' hn
    have hd : |2*point (u i)-2*point (v i)| ≤ 3*exp (-(j i:ℝ))*exp (-(b*j i)) := by
      rw [abs_sub_comm,mul_assoc,← exp_add,show -(j i:ℝ)+ -(b*j i) = -((b+1)*j i) by ring]
      exact hw'.2.2.1
    simpa only [Real.norm_eq_abs, Gfinite, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      using perturb hn (exp_pos _) (by positivity) hd he'.le hs'
  simpa using h₃.add h₁

end XXZ.Step70.Shift
