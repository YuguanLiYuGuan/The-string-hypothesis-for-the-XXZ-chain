import AFVGap
import Mathlib.Data.Matrix.Basis

/-! The projection for the actual normalized column with one extra site. -/
noncomputable section
namespace XXZ.StringsIX.Highest
open AnnalsGibbs.Distinct.ColumnTrace Reduction Filter Matrix
open scoped Topology Matrix.Norms.Operator
set_option maxHeartbeats 1300000
variable {n : ℕ} {c : Resonance.Model} {z : ℝ}

private theorem matrixAnalytic {J : Type} [Fintype J] [DecidableEq J]
    {F : Param n → Matrix J J ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun p => F p i j) 0) : AnalyticAt ℂ F 0 := by
  have hf : F = ∑ i, ∑ j, fun t => F t i j • Matrix.single i j (1 : ℂ) := by
    funext t
    simp only [Finset.sum_apply,Matrix.smul_single,smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single _
  rw [hf]
  exact Finset.univ.analyticAt_sum fun i _ => Finset.univ.analyticAt_sum fun j _ =>
    (h i j).smul analyticAt_const

namespace Branch
variable (v : Branch c z n)

def remainder (p : Param n) := rest (distinguished c n) (v.line p) (v.scaled p)
def projection (p : Param n) := Projected.pole (v.scaled p) (v.remainder p)

theorem analytic_scaled : AnalyticAt ℂ v.scaled 0 :=
  matrixAnalytic v.scale_analytic.self_of_nhds

theorem analytic_remainder : AnalyticAt ℂ v.remainder 0 := by
  apply matrixAnalytic
  intro i j
  exact (v.scale_analytic.self_of_nhds i j).sub
    ((analyticAt_pi_iff.mp v.regular i).mul
      (v.scale_analytic.self_of_nhds (distinguished c n) j))

theorem analytic_projection (hp : c.p.Coprime c.s) (hw : c.w.im = Real.pi) :
    AnalyticAt ℂ v.projection 0 := by
  have hu : IsUnit (1-v.remainder 0) := Projected.invert_one (v.decay hp hw)
  exact (v.analytic_scaled.sub v.analytic_remainder).mul
    ((analyticAt_inverse (𝕜:=ℂ) hu.unit).comp_of_eq (f:=fun p => 1-v.remainder p)
      (analyticAt_const.sub v.analytic_remainder) rfl)

theorem projection_bound (hp : c.p.Coprime c.s) (hw : c.w.im = Real.pi) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ, ∀ᶠ p in 𝓝 0,
      Tendsto (fun L : ℕ => v.scaled p ^ L) atTop (𝓝 (v.projection p)) ∧
      ∀ L : ℕ, N ≤ L →
        ‖v.factor L p - Matrix.trace (projector c n * v.projection p)‖ ≤ Real.exp (-(γ*L)) := by
  obtain ⟨γ,hγ,N,h⟩ := Projected.weighted_decay v.analytic_scaled.continuousAt
    v.analytic_remainder.continuousAt
    (v.scale_fix.mono fun _ h => Projected.rest_equation (x:=distinguished c n) h)
    (v.decay hp hw) (projector c n)
  refine ⟨γ,hγ,N,?_⟩
  filter_upwards [h] with p hL
  constructor
  · rw [← tendsto_sub_nhds_zero_iff]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop N).mono fun L hN => (hL L hN).1)
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hγ))
  intro L hN
  rw [factor,trace_mul_comm (projector c n),← Matrix.trace_sub,← sub_mul]
  exact (hL L hN).2

theorem projection_laws (hp : c.p.Coprime c.s) (hw : c.w.im = Real.pi) :
    ∀ᶠ p in 𝓝 0,
      v.scaled p * v.projection p = v.projection p ∧
      v.projection p * v.scaled p = v.projection p ∧
      v.projection p * v.projection p = v.projection p ∧
      v.projection p *ᵥ v.line p = v.line p ∧
      ∀ w, ∃ a : ℂ, v.projection p *ᵥ w = a • v.line p := by
  obtain ⟨_,_,_,h⟩ := v.projection_bound hp hw
  filter_upwards [h,v.scale_fix] with p he hv
  have ht := he.1
  have h1 := (tendsto_add_atTop_iff_nat 1).mpr ht
  have ha : v.scaled p * v.projection p = v.projection p :=
    tendsto_nhds_unique (ht.const_mul _) (by simpa only [pow_succ'] using h1)
  have hb : v.projection p * v.scaled p = v.projection p :=
    tendsto_nhds_unique (ht.mul_const _) (by simpa only [pow_succ] using h1)
  have hc (L : ℕ) : v.scaled p ^ L * v.projection p = v.projection p := by
    induction L with
    | zero => simp
    | succ L ih => rw [pow_succ,Matrix.mul_assoc,ha,ih]
  have hd (L : ℕ) : v.scaled p ^ L *ᵥ v.line p = v.line p := by
    induction L with
    | zero => simp
    | succ L ih => rw [pow_succ',← mulVec_mulVec,ih,hv]
  have hu : Continuous fun A : Matrix (Space c n) (Space c n) ℂ => A *ᵥ v.line p :=
    continuous_id.matrix_mulVec continuous_const
  refine ⟨ha,hb,tendsto_nhds_unique (ht.mul_const _) (by simpa only [hc] using
    (tendsto_const_nhds (x:=v.projection p) (f:=atTop (α:=ℕ)))),?_,?_⟩
  · exact tendsto_nhds_unique (hu.continuousAt.tendsto.comp ht)
      (by simpa only [Function.comp_def,hd] using
        (tendsto_const_nhds (x:=v.line p) (f:=atTop (α:=ℕ))))
  intro w
  rw [projection,Projected.pole,remainder,rest,sub_sub_cancel,vecMulVec_mul,vecMulVec_mulVec]
  refine ⟨(v.scaled p (distinguished c n) ᵥ* Ring.inverse (1-v.remainder p)) ⬝ᵥ w,?_⟩
  funext i
  simp [remainder,rest,mul_comm]

theorem projection_overlap (hp : c.p.Coprime c.s) (hw : c.w.im = Real.pi) :
    Matrix.trace (projector c n * v.projection 0) = 1 ∧
      ∀ᶠ p in 𝓝 0, Matrix.trace (projector c n * v.projection p) ≠ 0 := by
  obtain ⟨_,_,_,h⟩ := v.projection_bound hp hw
  have hc : Continuous fun A : Matrix (Space c n) (Space c n) ℂ =>
      Matrix.trace (projector c n * A) := (continuous_const.matrix_mul continuous_id).matrix_trace
  have h1 : Matrix.trace (projector c n * v.projection 0) = 1 := by
    have hl := hc.continuousAt.tendsto.comp h.self_of_nhds.1
    have ht := (v.factor_one hp hw).comp
      (tendsto_id.prodMk (tendsto_const_nhds (x:=(0 : Param n))))
    apply tendsto_nhds_unique hl
    exact ht.congr fun L => trace_mul_comm _ _
  exact ⟨h1,(hc.continuousAt.comp (v.analytic_projection hp hw).continuousAt).eventually_ne
    (by simpa using h1.trans_ne one_ne_zero)⟩

theorem projected_trace_expansion (hp : c.p.Coprime c.s) (hw : c.w.im = Real.pi) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ, ∀ᶠ p in 𝓝 0, ∀ L : ℕ, N ≤ L →
      ∃ r : ℂ, ‖r‖ ≤ Real.exp (-(γ*L)) ∧
        inserted c z L p = v.value p ^ L * (Matrix.trace (projector c n * v.projection p) + r) := by
  obtain ⟨γ,hγ,N,h⟩ := v.projection_bound hp hw
  refine ⟨γ,hγ,N,?_⟩
  filter_upwards [h,v.selected] with p hf hs
  intro L hL
  have hn : v.value p ≠ 0 := hs.nonzero
  refine ⟨_,hf.2 L hL,?_⟩
  rw [add_sub_cancel,inserted,factor,scaled,smul_pow,smul_mul_assoc,Matrix.trace_smul,
    smul_eq_mul,inv_pow,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero L hn),one_mul]

#print axioms analytic_projection
#print axioms projection_laws
#print axioms projection_overlap
#print axioms projected_trace_expansion
end Branch
end XXZ.StringsIX.Highest
end
