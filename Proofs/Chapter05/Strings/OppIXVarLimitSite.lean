import StringsIX.OppIXVarLimitTrace
import StringsIX.RatBulkResult

/-! Match the opposite shifts in the two spin rows with the local
insertion from RatBulkDual. Interior weights suffice even at vanishing
final quantum integer. In particular the bulk mean in eq:local at
b=z=0 agrees with the logarithmic derivative in the segment argument. -/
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

/-- Two spectral arguments in the original spin matrices. -/
theorem localK_shifted (M : ℕ) (η u t : ℂ) (a b : Bool) :
    localK M η u (Spin.scalar M η u) (a,b) t *ᵥ unitLine M η =
      (Spin.scalar M η u)⁻¹ • BulkTrace.shifted M η u t (pack M η 1) a b := by
  rw [localK,Matrix.smul_mulVec]
  congr 1
  funext q
  unfold BulkTrace.shifted
  simp only [Matrix.mulVec,dotProduct,Matrix.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [Pass.pair,Pass.block,Matrix.of_apply,Finset.mul_sum,mul_assoc,unitLine]

theorem site_action (M : ℕ) (η u t : ℂ) (x y : Bits 1) (i : Aux M) :
    (∑ j, P M 1 η u (Spin.scalar M η u) t false i j x y * unitLine M η j) =
      (Spin.scalar M η u)⁻¹ * BulkTrace.shifted M η u t (pack M η 1) (x 0) (y 0) i := by
  have h : path false x y = [(x 0,y 0)] := by
    simp [path,line,List.ofFn_succ,Product.order,words]
  simp only [P_entry,h,chainK_singleton]
  exact congrFun (localK_shifted M η u t (x 0) (y 0)) i

theorem columnD_entry (hp : Interior M η) (u : ℂ) (x y : Bits 1) :
    (fun i => columnD M η u 0 1 i x y) =
      pack M η (BulkTrace.part (BulkTrace.insertion M η u) (x 0) (y 0)) := by
  funext i
  have hd := HasDerivAt.fun_sum (u:=Finset.univ)
    (fun j _ => (pair_diff M 1 η u (Spin.scalar M η u) (Product.order false 1)
      i j x y).hasDerivAt.mul_const (unitLine M η j))
  have he := hd.deriv
  change deriv (fun t => ∑ j, P M 1 η u (Spin.scalar M η u) t false i j x y *
    unitLine M η j) 0 = _ at he
  simp only [site_action] at he
  rw [← BulkTrace.insertion_pack hp,he]
  simp only [columnD,derivPass,Opp.error,mul_zero,zero_smul,sub_zero,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,derivM,mul_comm (unitLine M η _)]

theorem traceD_site_entry (hp : Interior M η) (u : ℂ) (x y : Bits 1) :
    traceD hp u 0 1 x y =
      (BulkTrace.part (BulkTrace.insertion M η u) (x 0) (y 0)).trace / ((M:ℂ)+1) := by
  rw [← dualLine_apply hp,← columnD_entry hp,dual_sum]
  simp only [traceD,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,trWeight]

theorem traceD_site (hp : Interior M η) (u : ℂ) :
    (traceD hp u 0 1).trace = (BulkTrace.insertion M η u).trace / ((M:ℂ)+1) := by
  rw [Matrix.trace,← BulkTrace.trace_parts]
  simp only [Matrix.diag_apply,traceD_site_entry,← Finset.sum_div]
  congr 1

theorem response_value (hp : Interior M η) (hg : Spin.scalar M η u ≠ 0) (Δ : ℝ) :
    blockMean (diffF (response hp u)) 0 0 Δ = BulkTrace.value M η u := by
  rw [response_zero_blockMean hp hg,traceD_site,← BulkTrace.mean_value hg 0,
    BulkTrace.mean_eq hg]
  rw [div_div,mul_comm _ (2:ℂ)]

theorem response_value_finite (hp : Interior M η) (hg : Spin.scalar M η u ≠ 0)
    (Δ : ℝ) (n : ℕ) :
    Cluster.bulkMean (freeExponent 0 0 Δ) (translates false (response hp u)) n =
      BulkTrace.value M η u := by
  rw [response_zero_mean hp hg,← response_zero_blockMean hp hg Δ,response_value hp hg]

theorem response_log {χ ζ : ℂ} (hp : Interior M η) (hχ : χ ≠ 0)
    (hg : Spin.scalar M η (BulkTrace.base M η ζ) ≠ 0) (Δ : ℝ) :
    blockMean (diffF (response hp (BulkTrace.base M η ζ))) 0 0 Δ =
      logDeriv (fun t => (BulkTrace.mat M η χ t).det) ζ / (2*(M+1:ℂ)) -
        logDeriv (BulkTrace.g M η χ) ζ / 2 := by
  rw [response_value hp hg,← BulkTrace.trace_log hχ hg,
    ← BulkTrace.mean_value hg 0,BulkTrace.mean_eq hg]

#print axioms XXZ.StringsIX.Resonance.Opp.localK_shifted
#print axioms XXZ.StringsIX.Resonance.Opp.site_action
#print axioms XXZ.StringsIX.Resonance.Opp.columnD_entry
#print axioms XXZ.StringsIX.Resonance.Opp.traceD_site_entry
#print axioms XXZ.StringsIX.Resonance.Opp.traceD_site
#print axioms XXZ.StringsIX.Resonance.Opp.response_value
#print axioms XXZ.StringsIX.Resonance.Opp.response_value_finite
#print axioms XXZ.StringsIX.Resonance.Opp.response_log
end XXZ.StringsIX.Resonance.Opp
end
