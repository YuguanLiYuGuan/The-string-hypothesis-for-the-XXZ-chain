import StringsIX.SeamIXPhysical
import StringsIX.WardIXDecay

noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open Complex Finset Matrix
open Filter hiding join
open Gibbs Gibbs.Bond Product XXZ.StringsIX.Resonance.Model
open Centered Centered.Cluster Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

variable {R m d : ℕ} {W : Q.Weights} {b z Δ : ℝ} {y : ℂ}

open Metric

namespace Seam
variable {α : Fin d → ℂ} {A B U V : JointOp d} {P Q : ChainOp} {r s : ℝ}

theorem charge_zero (b z Δ : ℝ) (v : Fin d → ℂ)
    (he : Related α A B) :
    Tendsto (fun R => eval (freeExponent b z Δ) v R (A R) -
          eval (freeExponent b z Δ) v R (B R)) atTop (𝓝 0) := by
  induction he with
  | elem P Q r w hp hq hg =>
    by_cases h₀ : r = 0
    · simp [h₀,scale_zero]
    have ht := XXZ.StringsIX.EndSpin.charged hp hq hg h₀ b z Δ
    simp only [eval_atom]
    exact (show _ from by
      have ha := (ht.const_mul (∑ i, v i * diagonal (scale α r w) i i)).sub
        (ht.const_mul (∑ i, v i * diagonal w i i))
      simpa only [mul_zero,sub_zero] using ha)
  | add _ _ i j =>
    simp only [Pi.add_apply,map_add,add_sub_add_comm]
    simpa only [add_zero] using i.add j
  | smul _ a i =>
    simp only [Pi.smul_apply,map_smul,smul_eq_mul,←mul_sub]
    simpa only [mul_zero] using i.const_mul a
  | congr _ ha hb i =>
    refine i.congr' ?_
    filter_upwards [ha,hb] with n h₁ h₂
    rw [h₁,h₂]

theorem charge_derivatives (b z : ℝ)
    (hr : Related α (U-base d Δ) (V-base d Δ))
    (v : Fin d → ℂ) (k : ℕ) (A B : JointOp d) (hx : Related α A B) :
    Tendsto (fun R => iteratedDeriv k
        (scalar (eval (freeExponent b z Δ) v R) (base d Δ R) (U R) (A R)) 0 -
      iteratedDeriv k
        (scalar (eval (freeExponent b z Δ) v R) (base d Δ R) (V R) (B R)) 0) atTop (𝓝 0) := by
  induction k generalizing A B with
  | zero =>
    simpa only [iteratedDeriv_zero,scalar,sandwich,zero_smul,NormedSpace.exp_zero,
      Matrix.one_mul,Matrix.mul_one] using charge_zero b z Δ v hx
  | succ k ih =>
    simp only [iteratedDeriv_succ',scalar_step]
    exact ih _ _ (hx.step Δ hr)

theorem equal_charged [NeZero d] {C C' : ℝ}
    (b z : ℝ)
    (hu : BoundaryInsertion Δ U C) (hv : BoundaryInsertion Δ V C')
    (hr : Related α (U-base d Δ) (V-base d Δ)) (v : Fin d → ℂ) (u : ℂ) :
    Tendsto (fun R => weighted b z Δ U v R u - weighted b z Δ V v R u)
      atTop (𝓝 0) := by
  have hol (H : JointOp d) (R : ℕ) : Differentiable ℂ (weighted b z Δ H v R) :=
    scalar_entire (eval (freeExponent b z Δ) v R) (base d Δ R) (H R) 1
  apply vanish_of_entire (F:=fun R => weighted b z Δ U v R - weighted b z Δ V v R)
    (fun R => (hol U R).sub (hol V R))
  · intro M _
    refine ⟨cost Δ C M v+cost Δ C' M v,add_nonneg (cost_nonneg ..) (cost_nonneg ..),?_⟩
    filter_upwards [eventually_ge_atTop 2] with R hR w hw
    exact (norm_sub_le ..).trans (add_le_add (hu.weighted_le b z v hR hw)
      (hv.weighted_le b z v hR hw))
  intro k
  refine (charge_derivatives b z hr v k _ _ (related_one α)).congr (fun R => ?_)
  rw [iteratedDeriv_sub (hol U R).contDiff.contDiffAt (hol V R).contDiff.contDiffAt]
  rfl

#print axioms charge_zero
#print axioms charge_derivatives
#print axioms equal_charged
end Seam
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
