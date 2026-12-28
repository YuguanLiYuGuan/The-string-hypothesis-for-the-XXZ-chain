import StringsIX.OppIXVarLimitTail
import StringsIX.CoreFamily
import StringsIX.RatBulkTrace

/-! At b=0 the entire sequence in eq:local consists of finite product
expectations. At z=0 as well the spin state is the normalized trace.
Every site downstream of the insertion preserves the auxiliary trace.
This holds in the original pair of rows, including interior weights
for which the final quantum integer vanishes. -/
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

theorem product_response_error (h : c.strip) (hp : Interior (c.s-1) (anisotropy c.t))
    (z Δ : ℝ) :
    ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧ ∀ᶠ w in 𝓝 z, ∀ k : ℕ,
      ‖mean (freeExponent 0 w Δ (k+1)) (response hp (c.w/2) k) -
        blockMean (diffF (response hp (c.w/2))) 0 w Δ‖ ≤ D * Real.exp (-δ*(k+1:ℕ)) := by
  simpa only [Cluster.product_bulk] using h.response_bulk_error hp (bulk_zero z Δ)

theorem product_response_tendsto (h : c.strip) (hp : Interior (c.s-1) (anisotropy c.t))
    (z Δ : ℝ) :
    Tendsto (fun k : ℕ => mean (freeExponent 0 z Δ (k+1)) (response hp (c.w/2) k))
      atTop (𝓝 (blockMean (diffF (response hp (c.w/2))) 0 z Δ)) := by
  simpa only [Cluster.product_bulk] using h.response_bulk_limit hp (bulk_zero z Δ)

theorem zero_expectation (Δ : ℝ) (A : Physical n) :
    mean (freeExponent 0 0 Δ n) A = A.trace / (2:ℂ)^n := by
  have he : freeExponent 0 0 Δ n = 0 := by
    simp [freeExponent,cutExponent,masked,field,Bond.pair]
  have hc : Fintype.card (Bits n) = 2^n := by
    simp [Bits]
  rw [mean,he,Gibbs.state,Gibbs.normalized,NormedSpace.exp_zero,smul_mul_assoc,one_mul,
    trace_smul,smul_eq_mul,trace_one,hc,Complex.natCast_re]
  simp [div_eq_mul_inv,mul_comm]

theorem leftScalar_trace (hp : Interior M η) (hg : Spin.scalar M η u ≠ 0)
    (σ : Equiv.Perm (Fin n)) (j : DoubleIndex M M) :
    (leftScalar hp u σ j).trace = (2:ℂ)^n * trWeight hp j := by
  obtain ⟨G,hG⟩ := (Inversion.Reorder.Interior.pack_bijective hp).2 (Pi.single j 1)
  have hf (x : Bits n) : leftScalar hp u σ j x x =
      (action M η u (words σ x) (words σ x) G).trace / ((M:ℂ)+1) := by
    let A := Matrix.of fun i k => pass0 M η u σ i k x x
    have e : A = (((Spin.scalar M η u)^n)⁻¹ • combined M M η u (words σ x) (words σ x)) := by
      ext i k
      rw [show A i k = pass0 M η u σ i k x x by rfl,pass0,Data.pair,Matrix.smul_apply,paired]
      rfl
    have hx : A *ᵥ pack M η G = fun i => pass0 M η u σ i j x x := by
      rw [hG,Matrix.mulVec_single_one]
      rfl
    rw [leftScalar_apply,← hx,e,packed_action hp,dualLine_apply]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply,hf,← Finset.sum_div]
  rw [Equiv.sum_comp (words σ) (fun x => (action M η u x x G).trace),
    BulkTrace.action_trace hg,trWeight,←hG,dualLine_apply,mul_div_assoc]

theorem trace_length_cast {m : ℕ} (h : n=m) (X : Physical n) :
    (transport h X).trace = X.trace := by subst m; rfl

theorem response_trace (hp : Interior M η) (hg : Spin.scalar M η u ≠ 0) (n : ℕ) :
    (response hp u n).trace = (2:ℂ)^n * (traceD hp u 0 1).trace := by
  rw [response,trace_length_cast,trace_sum,traceD,trace_sum,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [trace_join,leftScalar_trace hp hg,trace_smul,smul_eq_mul]
  ring

theorem response_zero_mean (hp : Interior M η) (hg : Spin.scalar M η u ≠ 0) (Δ : ℝ) (n : ℕ) :
    Cluster.bulkMean (freeExponent 0 0 Δ) (translates false (response hp u)) n =
      (traceD hp u 0 1).trace / 2 := by
  simp only [Cluster.product_bulk]
  rw [zero_expectation,response_trace hp hg,pow_succ]
  field_simp

/-- In this case all but the first increment have mean exactly zero.
No clustering or decay hypothesis occurs in the conclusion. -/
theorem response_zero_blockMean (hp : Interior M η) (hg : Spin.scalar M η u ≠ 0) (Δ : ℝ) :
    blockMean (diffF (response hp u)) 0 0 Δ = (traceD hp u 0 1).trace / 2 := by
  unfold blockMean
  rw [tsum_eq_single 0]
  · exact response_zero_mean hp hg Δ 0
  intro k hk
  rcases k with _ | k
  · exact False.elim (hk rfl)
  have h := (Cluster.product_intervals 0 Δ false (response hp u)).1
  rw [bulkMean_diffF zero_lt_one h,response_zero_mean hp hg,response_zero_mean hp hg,sub_self]

#print axioms XXZ.StringsIX.Resonance.Opp.product_response_error
#print axioms XXZ.StringsIX.Resonance.Opp.product_response_tendsto
#print axioms XXZ.StringsIX.Resonance.Opp.zero_expectation
#print axioms XXZ.StringsIX.Resonance.Opp.leftScalar_trace
#print axioms XXZ.StringsIX.Resonance.Opp.trace_length_cast
#print axioms XXZ.StringsIX.Resonance.Opp.response_trace
#print axioms XXZ.StringsIX.Resonance.Opp.response_zero_mean
#print axioms XXZ.StringsIX.Resonance.Opp.response_zero_blockMean
end XXZ.StringsIX.Resonance.Opp
end
