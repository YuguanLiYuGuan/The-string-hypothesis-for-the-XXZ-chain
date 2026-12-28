import XXZ.PhaseThreeChartExpand
import XXZ.PhaseThreeChartHolomorphic

/-! Analytic dependence of the divided formula away from poles of the
univariate normalization. In particular δ may vanish at the base point. -/
noncomputable section
open Polynomial Complex Filter
open scoped Topology
namespace XXZ.Step61.Chart.Family
open Step37 FcWronskian Step60.Fusion Orbit
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}
    {P Q R B V A T : E → ℂ[X]} {η a : E → ℂ} {v : ℂ}

theorem plus (h : AnalyticAt ℂ η x) (v : ℂ) :
    AnalyticAt ℂ (fun z => s (v+η z/2)) x := by
  unfold s
  fun_prop

theorem minus (h : AnalyticAt ℂ η x) (v : ℂ) :
    AnalyticAt ℂ (fun z => s (v-η z/2)) x := by
  unfold s
  fun_prop

theorem delta (h : AnalyticAt ℂ η x) (hs : sinh (η x) ≠ 0) (m : ℕ) :
    AnalyticAt ℂ (fun z => δ m (η z)) x := by
  unfold δ
  fun_prop

theorem pair_eval (hp : Family P x) (h : AnalyticAt ℂ η x) (v : ℂ) :
    AnalyticAt ℂ (fun z => pair (η z) (P z) v) x :=
  (hp.value (plus h v)).mul (hp.value (minus h v))

theorem W_at (hp : Family P x) (hq : Family Q x) (h : AnalyticAt ℂ η x)
    (hs : sinh (η x) ≠ 0) (hv : 0 < v.re) :
    AnalyticAt ℂ (fun z => (W (η z) (P z) (Q z)).eval (s v)) x := by
  have h₁ := plus h v
  have h₂ := minus h v
  have hn : s (v+η x/2)-s (v-η x/2) ≠ 0 := by
    rw [two_shifts,←sinh_two_mul]
    exact mul_ne_zero (sinh_right (v:=2*v) (by simp;linarith)) hs
  have ha := ((hp.value h₁).mul (hq.value h₂)).sub ((hp.value h₂).mul (hq.value h₁))
  have hb := h₁.sub h₂
  refine ((analyticAt_const (v:=1+s v) |>.mul ha).div hb hn).congr ?_
  filter_upwards [hb.continuousAt.eventually_ne hn] with z hz
  apply (div_eq_iff hz).mpr
  exact (W_eval (η z) (P z) (Q z) v).symm.trans (mul_comm _ _)

theorem part_at (hr : Family R x) (hb : Family B x) (hw : Family V x)
    (h : AnalyticAt ℂ η x) (N m d : ℕ) (v : ℂ) :
    AnalyticAt ℂ (fun z => partialW N m d (R z) (B z) (V z) (η z) v) x := by
  have hz : Family (fun _ : E => orbitLambda m d) x := const _
  exact ((hr.pair_eval h v).mul analyticAt_const).mul
    (hb.secant hw (hz.value (plus h v)) (hz.value (minus h v)) N)

theorem normal (hr : Family R x) (hb : Family B x) (hw : Family V x)
    (hA : Family A x) (hT : Family T x) (ha : AnalyticAt ℂ a x)
    (h : AnalyticAt ℂ η x) (hs : sinh (η x) ≠ 0) (hv : 0 < v.re) (N m d : ℕ) :
    AnalyticAt ℂ (fun z => normEval N m d (η z) (a z) (R z) (B z)
      (V z) (A z) (T z) v) x := by
  have hz : Family (fun _ : E => orbitLambda m d) x := const _
  have hq := (hr.mul (hb.comp hz)).add (constMul (delta h hs m) hA)
  have hu := hr.mul (hw.comp hz)
  simp only [normEval,linearW,eval_add]
  exact ((ha.mul (hq.pair_eval h v)).add (part_at hr hb hw h N m d v)).add
    ((W_at hT hq h hs hv).add (W_at hu hA h hs hv))

end XXZ.Step61.Chart.Family

