import AnnalsGibbs.ShiftRate
import AnnalsGibbs.ShiftResult
import AnnalsGibbs.DVIIIResult
import AnnalsGibbs.DVIIIResultLin

set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option maxHeartbeats 1400000
noncomputable section
open Filter Matrix Real
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace XXZ.AnnalsGibbs.Product.QuotientEstimate
open ScalarQuotient Gibbs Gibbs.Bond PassNorm
open Step61.Site.Fusion Step61.Site.Fusion.Spin.MetricForm.Line

variable {X Z : Type} {N : X → Z → ℕ → ℝ}

def Estimates (N : X → Z → ℕ → ℝ) : Prop :=
  ∃ C γ K : ℝ, 0 < C ∧ 0 < γ ∧ 0 < K ∧
    (∀ d : ℕ, 0 < d → ∃ D : ℝ, 0 < D ∧ ∀ x z n, d ≤ n →
      (N x z n)^2 ≤ C * exp (-γ*d) + D / √((n-d+1 : ℕ):ℝ)) ∧
    (∀ x z n k, N x z (n+k) ≤ K * N x z n * N x z k) ∧
    (∀ x z, Tendsto (N x z) atTop (𝓝 0)) ∧
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ x z, K * N x z n₀ < 1/2

theorem combine {c γ K : ℝ} (hγ : 0 < γ) (hn : ∀ x z n, 0 ≤ N x z n)
    (h1 : ∀ d : ℕ, 0 < d → ∃ D : ℝ, 0 < D ∧ ∀ x z n, d ≤ n →
      (N x z n)^2 ≤ c * exp (-γ*d) + D / √((n-d+1 : ℕ):ℝ))
    (h2 : ∀ x z n k, N x z (n+k) ≤ K * N x z n * N x z k) : Estimates N := by
  have hu (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ x z, N x z n < ε := by
    have ht : Tendsto (fun d : ℕ => exp (-γ*d)) atTop (𝓝 0) := by
      have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-γ)).le
        (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hγ))
      simpa only [mul_comm (-γ),Real.exp_nat_mul] using hg
    have ht' := ht.const_mul c
    rw [mul_zero] at ht'
    obtain ⟨d,hd,hd'⟩ := ((eventually_gt_atTop 0).and
      (ht'.eventually (gt_mem_nhds (show (0:ℝ) < ε^2/2 by positivity)))).exists
    obtain ⟨D,_,hD⟩ := h1 d hd
    have hcast : Tendsto (fun n : ℕ => ((n-d+1 : ℕ):ℝ)) atTop atTop := by
      apply tendsto_natCast_atTop_atTop.comp
      exact tendsto_atTop.2 fun a => (eventually_ge_atTop (a+d)).mono fun n hn => by omega
    have htD := (tendsto_const_nhds (x:=D)).div_atTop (Real.tendsto_sqrt_atTop.comp hcast)
    filter_upwards [eventually_ge_atTop d,htD.eventually
      (gt_mem_nhds (show (0:ℝ) < ε^2/2 by positivity))] with n hdn hsmall x z
    exact lt_of_pow_lt_pow_left₀ 2 hε.le ((hD x z n hdn).trans_lt
      ((add_lt_add hd' hsmall).trans_eq (by ring)))
  let K' := |K|+1
  have hk : 0 < K' := by unfold K'; positivity
  refine ⟨|c|+1,γ,K',by positivity,hγ,hk,?_,?_,?_,?_⟩
  · intro d hd
    obtain ⟨D,hD,h⟩ := h1 d hd
    exact ⟨D,hD,fun x z n hdn => (h x z n hdn).trans (add_le_add_left
      (mul_le_mul_of_nonneg_right ((le_abs_self c).trans (le_add_of_nonneg_right zero_le_one))
        (exp_pos _).le) _)⟩
  · exact fun x z n k => (h2 x z n k).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one))
        (hn x z n)) (hn x z k))
  · intro x z
    exact Metric.tendsto_nhds.mpr fun ε hε => (hu ε hε).mono fun n h => by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hn x z n)]
      exact h x z
  · obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop 0).and (hu ((1/2)/K') (by positivity))).exists
    exact ⟨n,hn,fun x z => (lt_div_iff₀' hk).mp (h x z)⟩

variable [TopologicalSpace Z] [CompactSpace Z] {b z Δ : Z → ℝ}
def S (b z Δ : Z → ℝ) (u : Z) := root (freeExponent (b u) (z u) (Δ u))

theorem free_middle (u : Z) : Middle (replaced (S b z Δ u)) := by
  apply Gibbs.middle
  intro n
  unfold S
  rw [root_eq _ (free_self _ _ _ _)]
  exact state_trace (free_self _ _ _ _)

theorem error (hb : Continuous b) (hz : Continuous z) (hΔ : Continuous Δ) (d : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ u n, d ≤ n → deviation (S b z Δ u) d n ≤ D / √((n-d+1 : ℕ):ℝ) := by
  obtain ⟨C,hC,h⟩ := compact_refresh hb hz hΔ d
  refine ⟨√C,by positivity,fun u n hn => ?_⟩
  rw [← Real.sqrt_div hC.le]
  exact max_le (Real.le_sqrt_of_sq_le (h u n hn false)) (Real.le_sqrt_of_sq_le (h u n hn true))

#print axioms combine
#print axioms free_middle
#print axioms error
end XXZ.AnnalsGibbs.Product.QuotientEstimate
end
