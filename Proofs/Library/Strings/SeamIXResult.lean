import StringsIX.SeamIXBond
import StringsIX.SeamIXLimit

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
variable {α : Fin d → ℂ} {A B U V : JointOp d} {r s : ℝ}

open Fast

theorem interaction_limit {A : ℂ} (ha : A ≠ 0)
    (he : W.s = Q.Generic.ABA.Limit.s A)
    (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ) (m : ℕ) :
    Tendsto (fun r => perturbation (d:=m+1) W (along A r)) atTop
      (𝓝 (twisted (angle W A m) Δ - untwisted (m+1) Δ)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have hv : Tendsto (fun r => changeBlock W (along A r) i.2.1 j.2.1 0) atTop
      (𝓝 (Fast.top W A m i.2.1 j.2.1 - delta i.2.1 j.2.1 • (1:Block))) :=
    (block_lim ha he _ _).sub_const _
  have hl := (((change_lim ha he i.2.1 j.2.1).mul_const (sectionK W 0 i.1 j.1)).add
    (hv.mul_const (dot (fun a => sectionK W a i.1 j.1)))).mul_const (sectionK W 0 i.2.2 j.2.2)
  have hc : Continuous (fun M : Block => 2 * W.s W.η * Matrix.trace M) :=
    continuous_const.mul continuous_id.matrix_trace
  simp only [Matrix.zero_mul,zero_add] at hl
  have ht := (hc.tendsto _).comp hl
  simp only [Function.comp_def,trace_bias A hw hΔ i j] at ht
  refine ht.congr fun r => ?_
  rw [perturbation,of_apply,(regular_change W _ _ _).dot_mul (regular_K W _ _)]

theorem exponential_tail {A : ℂ} (ha : A ≠ 0)
    (he : W.s = Q.Generic.ABA.Limit.s A)
    (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (hc : BergamaschiChen (linkTemperature b z Δ)) (m : ℕ) :
    Tendsto (fun r : ℝ => Z W z b (m+1) (along A r)) atTop
      (𝓝 (XXZ.AnnalsGibbs.Distinct.trace z (m+1) : ℂ)) :=
  Z_seam (angle W A m) hc ⟨A,he⟩ hw hΔ
    (fun _ _ hy => Z_limit_of_ends ⟨A,he⟩ hw hΔ (end_limits hc) hy)
    (eventually_good ha he (m+1)) (interaction_limit ha he hw hΔ m)

theorem exponential_nonzero {A : ℂ} (ha : A ≠ 0)
    (he : W.s = Q.Generic.ABA.Limit.s A)
    (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (hc : BergamaschiChen (linkTemperature b z Δ)) :
    Nonvanishing W z b := by
  intro m
  have hn := Z_ne_zero W z m 0
  rw [Z_atZero] at hn
  obtain ⟨r,hg,hr⟩ := ((eventually_good ha he (m+1)).and
    ((exponential_tail ha he hw hΔ hc m).eventually_ne hn)).exists
  exact ⟨along A r,hg,hr⟩

#print axioms interaction_limit
#print axioms exponential_tail
#print axioms exponential_nonzero
end Seam
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
