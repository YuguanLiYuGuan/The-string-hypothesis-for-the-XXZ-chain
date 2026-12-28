import StringsIX.ProjIXResidual
import StringsIX.ProjIXLog

/-! At fixed order of the temperature expansion the logarithm per
site of the projected finite trace can be replaced by the logarithm
of the continued leading eigenvalue. No uniform spectral gap in
the order of the expansion is assumed. -/
noncomputable section
namespace XXZ.StringsIX.Highest
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset Singlet Resonance.Model QtmClose
open scoped Topology
set_option maxHeartbeats 750000
variable {n : ℕ} (c : Resonance.Model)


open Matrix Reduction
open scoped Matrix.Norms.Operator
def inserted (z : ℝ) (L : ℕ) (p : Param n) :=
  Matrix.trace (columnM c z p ^ L * projector c n)

variable {c} {z : ℝ}

def Branch.factor (v : Branch c z n) (L : ℕ) (p : Param n) :=
  Matrix.trace (v.scaled p ^ L * projector c n)

theorem Branch.factor_analytic (v : Branch c z n) :
    ∀ᶠ p in 𝓝 0, ∀ L, AnalyticAt ℂ (v.factor L) p := by
  filter_upwards [v.scale_analytic] with p hp
  have ha (L : ℕ) (i j : Space c n) :
      AnalyticAt ℂ (fun y => (v.scaled y ^ L) i j) p := by
    induction L generalizing i j with
    | zero => simp only [pow_zero]; exact analyticAt_const
    | succ L ih =>
      simp only [pow_succ,Matrix.mul_apply]
      apply Finset.analyticAt_fun_sum
      intro k _
      exact (ih i k).mul (hp k j)
  intro L
  change AnalyticAt ℂ (fun y => Matrix.trace (v.scaled y ^ L * projector c n)) p
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro k _
  exact (ha L i k).mul analyticAt_const

theorem Branch.factor_one (v : Branch c z n) (hp : c.p.Coprime c.s)
    (hw : c.w.im = Real.pi) :
    Tendsto (fun p : ℕ × Param n => v.factor p.1 p.2) (atTop ×ˢ 𝓝 0) (𝓝 1) := by
  have ha : ContinuousAt v.scaled 0 := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    exact (v.scale_analytic.self_of_nhds i j).continuousAt
  exact Projected.projected_trace ha v.regular.continuousAt v.scale_fix
    (x:=distinguished c n) (by rw [v.initial,normalized])
    (D:=projector c n) (by rw [v.initial,keeps]) (v.decay hp hw)

theorem Branch.product (v : Branch c z n) (L : ℕ) :
    inserted c z (n:=n) L =ᶠ[𝓝 0] fun p => v.value p ^ L * v.factor L p := by
  filter_upwards [v.selected] with p hp
  have hn : v.value p ≠ 0 := hp.nonzero
  rw [inserted,factor,scaled,smul_pow,smul_mul_assoc,Matrix.trace_smul,smul_eq_mul,
    inv_pow,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero L hn),one_mul]

theorem Branch.mixed_trace (v : Branch c z n) (hp : c.p.Coprime c.s)
    (hw : c.w.im = Real.pi) {ι : Type} [LinearOrder ι] (e : ι → Param n) (S : Finset ι) :
    Tendsto (fun L : ℕ =>
      Jets.mixed e S (fun p => log (inserted c z L p)) 0 / (L:ℂ)) atTop
        (𝓝 (Jets.mixed e S (fun p => log (v.value p)) 0)) := by
  have h := Projected.mixed_limit v.value_analytic (by positivity : 0 < 2*Real.cosh (z/2))
    v.value_zero v.factor_analytic (v.factor_one hp hw) e S
  refine h.congr fun L => ?_
  have he : (fun p => log (inserted c z (n:=n) L p)) =ᶠ[𝓝 0]
      fun p => log (v.value p ^ L * v.factor L p) :=
    (v.product L).mono fun _ ht => congrArg log ht
  rw [(Jets.congr e he S).self_of_nhds]

#print axioms Branch.factor_analytic
#print axioms Branch.factor_one
#print axioms Branch.product
#print axioms Branch.mixed_trace
end XXZ.StringsIX.Highest
end
