import StringsIX.FreeIXProjector

/-! The modified closing matrix still fixes the initial column vector.
The projected trace comparison therefore applies to a free Gibbs chain. -/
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
def opened (z : ℝ) (L : ℕ) (p : Param n) :=
  Matrix.trace (columnM c z p ^ L * OpenEnd.cutM c n)

variable {c} {z : ℝ}

def Branch.openedFactor (v : Branch c z n) (L : ℕ) (p : Param n) :=
  Matrix.trace (v.scaled p ^ L * OpenEnd.cutM c n)

theorem Branch.openedFactor_analytic (v : Branch c z n) :
    ∀ᶠ p in 𝓝 0, ∀ L, AnalyticAt ℂ (v.openedFactor L) p := by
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
  change AnalyticAt ℂ (fun y => Matrix.trace (v.scaled y ^ L * OpenEnd.cutM c n)) p
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro k _
  exact (ha L i k).mul analyticAt_const

theorem Branch.openedFactor_one (v : Branch c z n) (hp : c.p.Coprime c.s)
    (hw : c.w.im = Real.pi) :
    Tendsto (fun p : ℕ × Param n => v.openedFactor p.1 p.2) (atTop ×ˢ 𝓝 0) (𝓝 1) := by
  have ha : ContinuousAt v.scaled 0 := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    exact (v.scale_analytic.self_of_nhds i j).continuousAt
  exact Projected.projected_trace ha v.regular.continuousAt v.scale_fix
    (x:=distinguished c n) (by rw [v.initial,normalized])
    (D:=OpenEnd.cutM c n) (by rw [v.initial,OpenEnd.keeps]) (v.decay hp hw)

theorem Branch.openedProduct (v : Branch c z n) (L : ℕ) :
    opened c z (n:=n) L =ᶠ[𝓝 0] fun p => v.value p ^ L * v.openedFactor L p := by
  filter_upwards [v.selected] with p hp
  have hn : v.value p ≠ 0 := hp.nonzero
  rw [opened,openedFactor,scaled,smul_pow,smul_mul_assoc,Matrix.trace_smul,smul_eq_mul,
    inv_pow,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero L hn),one_mul]

theorem Branch.mixed_opened (v : Branch c z n) (hp : c.p.Coprime c.s)
    (hw : c.w.im = Real.pi) {ι : Type} [LinearOrder ι] (e : ι → Param n) (S : Finset ι) :
    Tendsto (fun L : ℕ =>
      Jets.mixed e S (fun p => log (opened c z L p)) 0 / (L:ℂ)) atTop
        (𝓝 (Jets.mixed e S (fun p => log (v.value p)) 0)) := by
  have h := Projected.mixed_limit v.value_analytic (by positivity : 0 < 2*Real.cosh (z/2))
    v.value_zero v.openedFactor_analytic (v.openedFactor_one hp hw) e S
  refine h.congr fun L => ?_
  have he : (fun p => log (opened c z (n:=n) L p)) =ᶠ[𝓝 0]
      fun p => log (v.value p ^ L * v.openedFactor L p) :=
    (v.openedProduct L).mono fun _ ht => congrArg log ht
  rw [(Jets.congr e he S).self_of_nhds]

#print axioms Branch.openedFactor_analytic
#print axioms Branch.openedFactor_one
#print axioms Branch.openedProduct
#print axioms Branch.mixed_opened
end XXZ.StringsIX.Highest
end
