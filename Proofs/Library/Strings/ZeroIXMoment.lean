import StringsIX.ZeroIXBasic

noncomputable section
namespace XXZ.StringsIX.FiniteDifference
open Finset Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 960000
variable {I : Type} [DecidableEq I] {i : I} {A B : Finset I}
  {F : Finset I → ℂ} {N : I → Finset I}

/- Only a one-dimensional Schwarz lemma is used, with arbitrary
background vector. The factors do not have to commute. -/
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def radius := (32 * Real.exp 1)⁻¹
theorem radius_pos : 0 < radius := by unfold radius; positivity
theorem radius_small : radius < 1 := by
  rw [radius,inv_lt_one₀ (by positivity)]
  linarith [Real.add_one_le_exp 1]

def moment (φ : E → ℂ) (v : I → E) (x : ℂ) (Y : E) (U : Finset I) :=
  φ (Y + x • ∑ i ∈ U, v i)

variable {φ : E → ℂ} {v : I → E} {x : ℂ}

theorem split (φ : E → ℂ) (v : I → E) (x : ℂ) (Y : E) (hi : i ∉ A) :
    diff (moment φ v x Y) (insert i A) ∅ =
      diff (moment φ v x Y) A ∅ - diff (moment φ v x (Y+x • v i)) A ∅ := by
  rw [diff_insert _ hi]
  congr 1
  rw [diff,diff]
  refine sum_congr rfl fun U hU => ?_
  have hh := notMem_mono (mem_powerset.mp hU) hi
  simp only [union_insert,union_empty,moment,sum_insert hh,smul_add,add_assoc]

theorem bound (hp : ∀ Y Z : E, Differentiable ℂ (fun z : ℂ => φ (Y+z • Z)))
    (hs : ∀ Y, ‖φ Y‖ ≤ Real.exp ‖Y‖)
    (hv : ∀ i, ‖v i‖ ≤ 1) (hx : ‖x‖ < radius) (A : Finset I) (Y : E) :
    ‖diff (moment φ v x Y) A ∅‖ ≤ (1/16:ℝ)^A.card * Real.exp ‖Y‖ := by
  induction A using Finset.induction_on generalizing Y with
  | empty => simpa [diff_empty,moment] using hs Y
  | @insert i A hi ih =>
    let f := fun z : ℂ => diff (moment φ v x (Y+z • v i)) A ∅
    have hf : Differentiable ℂ f := by
      unfold f diff
      apply Differentiable.fun_sum
      intro U _
      apply Differentiable.const_mul
      have h := hp (Y+x • ∑ k ∈ U ∪ ∅, v k) (v i)
      have he (z : ℂ) : moment φ v x (Y+z • v i) (U∪∅) =
          φ (Y+x • ∑ k ∈ U ∪ ∅, v k + z • v i) := by
        rw [moment,add_right_comm]
      simp only [he]
      exact h
    have h₀ : f 0 = diff (moment φ v x Y) A ∅ := by simp [f]
    let M := (1/16:ℝ)^A.card * Real.exp ‖Y‖ * Real.exp 1
    have hb (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖f z‖ ≤ M := by
      have h : ‖z • v i‖ ≤ 1 := by
        rw [norm_smul]; exact (mul_le_mul hz (hv i) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      apply (ih _).trans
      rw [show M = (1/16:ℝ)^A.card * Real.exp (‖Y‖+1) from by simp [M,Real.exp_add,mul_assoc]]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        ((norm_add_le _ _).trans (by linarith))) (by positivity)
    have ht : Set.MapsTo f (ball 0 1) (closedBall (f 0) (2*M)) := by
      intro z hz
      rw [mem_closedBall,dist_eq_norm]
      rw [mem_ball_zero_iff] at hz
      exact (norm_sub_le _ _).trans (by linarith only [hb z hz.le,hb 0 (by simp)])
    have hd := Complex.dist_le_div_mul_dist_of_mapsTo_ball hf.differentiableOn ht
      (mem_ball_zero_iff.mpr (hx.trans radius_small))
    rw [split _ _ _ _ hi, ←h₀, ←dist_eq_norm,dist_comm,card_insert_of_notMem hi,pow_succ]
    refine hd.trans ?_
    rw [div_one,dist_zero_right]
    refine (mul_le_mul_of_nonneg_left hx.le (by unfold M; positivity : 0 ≤ 2*M)).trans ?_
    unfold M radius
    have he : Real.exp 1 ≠ 0 := (Real.exp_pos _).ne'
    exact le_of_eq (by field_simp; ring)

#print axioms bound
end XXZ.StringsIX.FiniteDifference
end
