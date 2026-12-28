import StringsIX.OppIXVarLimitField

/-! A period of the spectral argument changes signs on the two
auxiliary indices of each row. Contracting with the scalar line
and its dual forces the two sums of these indices to be the same,
so the signs cancel at every displacement. This gives joint
continuity at the actual spectral argument of the resonant model. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic Step61.Site.Fusion.Spin.MetricForm
open Matrix Finset Product Product.ScalarQuotient Model
open Gibbs Gibbs.Bond Gibbs.Centered
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 600000
variable {M n : ℕ} {η u : ℂ} {hp : Interior M η} {c : Model} {Δ z : ℝ}
open Step61.Site.Fusion.Spin.MetricForm.Line
open AnnalsGibbs.Inversion
open Complex (I)
variable {phaseBit : Bool} {b w t x y B K δ : ℝ} {v : ℂ}

theorem pair_period_same_count (η u G d : ℂ) (q : ℕ) (σ : Equiv.Perm (Fin n))
    (i j : DoubleIndex M M) (h : auxDown i = auxDown j) :
    Opp.pair M n η (u+q*(Real.pi:ℂ)*I) G d σ i j =
    Opp.pair M n η u G d σ i j := by
  have hs : Gauge.sign q ^ n * Gauge.sign q ^ i.1.val / Gauge.sign q ^ j.1.val *
      (Gauge.sign q ^ n * Gauge.sign q ^ i.2.val / Gauge.sign q ^ j.2.val) = 1 := by
    unfold auxDown at h
    rw [div_mul_div_comm,mul_mul_mul_comm,←mul_pow,Gauge.pair,one_pow,one_mul,
      ←pow_add,←pow_add,h]
    exact div_self (by simp [Gauge.sign])
  unfold Opp.pair
  apply congrArg (fun X : Physical n => (G^n)⁻¹ • X)
  rw [show u+q*(Real.pi:ℂ)*I+η+d/4 = u+η+d/4+q*(Real.pi:ℂ)*I by ring,
    show u+q*(Real.pi:ℂ)*I-d/4 = u-d/4+q*(Real.pi:ℂ)*I by ring,
    row_shift,row_shift,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hs,one_smul]

theorem traceD_period (hp : Interior M η) (u : ℂ) (q n : ℕ) :
    traceD hp (u+q*(Real.pi:ℂ)*I) 0 n = traceD hp u 0 n := by
  unfold traceD
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : auxDown i = M
  · apply congrArg (fun X : Physical n => trWeight hp i • X)
    unfold columnD
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : auxDown j = M
    · have hh := hi.trans hj.symm
      simp only [derivPass,Opp.error,scalar_shift,mul_zero,zero_smul,sub_zero,
        pair_period_same_count η u _ _ q _ i j hh]
    rw [unitLine_zero η hj,zero_smul,zero_smul]
  rw [trWeight,dualLine_zero hp hi,zero_smul,zero_smul]

theorem response_period (hp : Interior M η) (hg : Spin.scalar M η u ≠ 0) (q : ℕ) :
    response hp (u+q*(Real.pi:ℂ)*I) = response hp u := by
  have hg' : Spin.scalar M η (u+q*(Real.pi:ℂ)*I) ≠ 0 := by rwa [scalar_shift]
  funext n
  have h := traceD_period hp u q (n+1)
  rw [traceD_succ hp hg',traceD_succ hp hg,traceD_period] at h
  exact add_left_cancel h

theorem centre_period (hp : Interior M η) (hg : Spin.scalar M η u ≠ 0) (q : ℕ)
    (b Δ : ℝ) :
    centre hp (u+q*(Real.pi:ℂ)*I) b Δ = centre hp u b Δ := by
  funext z
  rw [centre,centre,response_period hp hg]

theorem centre_joint_period (hg : Spin.scalar M η u ≠ 0) (q : ℕ)
    (hc : ContinuousAt (fun a : ℂ × ℝ => centre hp a.1 b Δ a.2) (u,z)) :
    ContinuousAt (fun a : ℂ × ℝ => centre hp a.1 b Δ a.2)
      (u+q*(Real.pi:ℂ)*I,z) := by
  let T := q*(Real.pi:ℂ)*I
  let x : ℂ × ℝ := (u+T,z)
  let g (a : ℂ × ℝ) := (a.1-T,a.2)
  have h : g x = (u,z) := by simp [g,x]
  have hG : Continuous (fun a : ℂ × ℝ => Spin.scalar M η (g a).1) := by
    unfold Spin.scalar Spin.S g
    fun_prop
  have hu : Spin.scalar M η (g x).1 ≠ 0 := by rwa [h]
  rw [← h] at hc
  have H : Continuous g := by unfold g; fun_prop
  refine (hc.comp (x:=x) H.continuousAt).congr ?_
  filter_upwards [(hG.continuousAt (x:=x)).eventually_ne hu] with a ha
  have he := congrFun (centre_period hp ha q b Δ) a.2
  change centre hp (a.1-T) b Δ a.2 = centre hp a.1 b Δ a.2
  change centre hp (a.1-T+T) b Δ a.2 = centre hp (a.1-T) b Δ a.2 at he
  rwa [sub_add_cancel,eq_comm] at he

theorem centre_model_joint (hp : Interior (c.s-1) (anisotropy c.t)) (h : c.strip)
    (hu : uniformBulk b z Δ) :
    ContinuousAt (fun a : ℂ × ℝ => centre hp a.1 b Δ a.2) (c.w/2,z) := by
  obtain ⟨q,hq⟩ := c.shift_arg
  rw [hq]
  have hm : c.s-1 = c.s-2+1 := by have := c.two_le; omega
  generalize c.s-1 = m at hm hp ⊢
  subst m
  have hg := scalar_ne_point (c.s-2+1) (Gauge.pick c.p) c.t (c.w.im-Real.pi) c.hw
  exact centre_joint_period hg q (centre_strict_joint hp hu h.angle c.hw)

#print axioms XXZ.StringsIX.Resonance.Opp.pair_period_same_count
#print axioms XXZ.StringsIX.Resonance.Opp.traceD_period
#print axioms XXZ.StringsIX.Resonance.Opp.response_period
#print axioms XXZ.StringsIX.Resonance.Opp.centre_period
#print axioms XXZ.StringsIX.Resonance.Opp.centre_joint_period
#print axioms XXZ.StringsIX.Resonance.Opp.centre_model_joint
end XXZ.StringsIX.Resonance.Opp
end
