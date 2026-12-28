import ProofPropagationPower

/-! Local uniformity of the analytic pressure and amplitude in the
coupling and field, allowing the real anisotropy to vary as well. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Propagation
open MeasureTheory Set Filter
open Gibbs Gibbs.Bond Product
open scoped Classical Topology

variable {b Δ z θ r : ℝ} {f : H} {μ : ℂ}

set_option maxHeartbeats 1350000

abbrev Mixed := ℝ × Params
def toComplex (q : Mixed) : Parameters := (q.1,q.2)
def toMixed (q : RealParams) : Mixed := (q.1,q.2.1,q.2.2)

def branchPressure (t : Operator → ℂ) (d : ℝ) (w : Params) :=
  Complex.log (t (pairStep d w)) - w.2/2

def amplitude (t : Operator → ℂ) (P : Operator → Operator) (d : ℝ) (w : Params) :=
  (t (pairStep d w))⁻¹ * pairLeft w (P (pairStep d w) rightEnd)

variable {p : RealParams} {t : Operator → ℂ} {P : Operator → Operator}

theorem mixed_continuous : Continuous toMixed := by unfold toMixed; fun_prop

theorem step_at (p : RealParams) :
    Tendsto (fun q : Mixed => pairStep q.1 q.2)
      (𝓝 (toMixed p)) (𝓝 (transfer (point p))) := by
  have h : Continuous toComplex := by unfold toComplex; fun_prop
  exact (continuous_transfer.comp h).tendsto (toMixed p)

theorem pressure_real (h : Branch p t P) :
    ∀ᶠ r in 𝓝 p, branchPressure t r.1 (toMixed r).2 = (pressure r.2.1 r.1 r.2.2 : ℂ) := by
  filter_upwards [((continuous_transfer.comp point_continuous).tendsto p).eventually h.near]
    with r hr
  have he : t (pairStep r.1 (toMixed r).2) = ↑(lambda r.2.1 r.1 r.2.2) :=
    gap_identifies_lambda r.2.1 r.1 r.2.2 hr.1 hr.2
  rw [branchPressure,he,gibbs_pressure,Complex.ofReal_sub,Complex.ofReal_log (lambda_pos _ _ _).le]
  push_cast
  rfl

theorem regular (h : Branch p t P) :
    ∀ᶠ q in 𝓝 (toMixed p), AnalyticAt ℂ (branchPressure t q.1) q.2 ∧
      AnalyticAt ℂ (amplitude t P q.1) q.2 ∧ amplitude t P q.1 q.2 ≠ 0 := by
  have hn := h.near.self_of_nhds
  have he : t (transfer (point p)) ∈ Complex.slitPlane := by
    rw [h.center]
    exact Or.inl (lambda_pos _ _ _)
  have ht : ContinuousAt (fun q : Mixed => t (pairStep q.1 q.2)) (toMixed p) :=
    h.root.continuousAt.tendsto.comp (step_at p)
  have hP : ContinuousAt (fun q : Mixed => P (pairStep q.1 q.2)) (toMixed p) :=
    h.projection.continuousAt.tendsto.comp (step_at p)
  have hL : ContinuousAt (fun q : Mixed => pairLeft q.2) (toMixed p) :=
    (analytic_pairLeft _).continuousAt.comp continuous_snd.continuousAt
  have ha : ContinuousAt (fun q : Mixed => amplitude t P q.1 q.2) (toMixed p) :=
    (ht.inv₀ hn.1).mul (hL.clm_apply (hP.clm_apply continuousAt_const))
  have h0 : amplitude t P p.1 (toMixed p).2 ≠ 0 := by
    refine mul_ne_zero (inv_ne_zero hn.1) ?_
    simp only [pairLeft,pairStep,left_read,complexLeft_real,toMixed]
    exact hn.2.nonzero
  filter_upwards [(step_at p).eventually (h.near.and
    (h.root.eventually_analyticAt.and h.projection.eventually_analyticAt)),
    ht.tendsto.eventually (Complex.isOpen_slitPlane.eventually_mem he),ha.eventually_ne h0]
    with q hq hsl hne
  have htq : AnalyticAt ℂ (fun w => t (pairStep q.1 w)) q.2 :=
    hq.2.1.comp (analytic_pair _ _)
  have hPq : AnalyticAt ℂ (fun w => P (pairStep q.1 w)) q.2 :=
    hq.2.2.comp (analytic_pair _ _)
  exact ⟨(htq.clog hsl).sub ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).div_const,
    (htq.inv hq.1.1).mul (eval_pair (analytic_pairLeft _) (eval_pair hPq analyticAt_const)),hne⟩

theorem uniform_error (h : Branch p t P) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ᶠ q in 𝓝 (toMixed p), ∀ n : ℕ, 0 < n →
      ‖pairRatio q.1 (branchPressure t q.1) n q.2 - amplitude t P q.1 q.2‖ ≤
        C * Real.exp (-γ*n) := by
  obtain ⟨C,γ,hC,hγ,hpow⟩ := uniform_power h
  let W (q : Mixed) := ‖(t (pairStep q.1 q.2))⁻¹‖ * ‖pairLeft q.2‖ * ‖rightEnd‖
  have ht : ContinuousAt (fun q : Mixed => t (pairStep q.1 q.2)) (toMixed p) :=
    h.root.continuousAt.tendsto.comp (step_at p)
  have hL : ContinuousAt (fun q : Mixed => pairLeft q.2) (toMixed p) :=
    (analytic_pairLeft _).continuousAt.comp continuous_snd.continuousAt
  have hW : ContinuousAt W (toMixed p) :=
    ((ht.inv₀ h.near.self_of_nhds.1).norm.mul hL.norm).mul continuousAt_const
  have hw : 0 ≤ W (toMixed p) := by unfold W; positivity
  have hq : Tendsto toComplex (𝓝 (toMixed p)) (𝓝 (point p)) :=
    (show Continuous toComplex by unfold toComplex; fun_prop).tendsto (toMixed p)
  refine ⟨(W (toMixed p)+1)*C*Real.exp γ,γ,by positivity,hγ,?_⟩
  filter_upwards [(step_at p).eventually h.near,hq.eventually hpow,
    hW.eventually (gt_mem_nhds (lt_add_one (W (toMixed p))))] with q hw' hball hle
  rintro (_ | n) hn'
  · contradiction
  unfold branchPressure amplitude
  rw [pairRatio_succ q.1 (fun w => t (pairStep q.1 w)) n q.2 hw'.1,← mul_sub,
    ← map_sub,← sub_apply,norm_mul]
  have hpw : ‖((t (pairStep q.1 q.2))⁻¹ • pairStep q.1 q.2)^n - P (pairStep q.1 q.2)‖ ≤
      C * Real.exp (-γ*n) := hball n
  calc
    _ ≤ ‖(t (pairStep q.1 q.2))⁻¹‖ * (‖pairLeft q.2‖ * ((C * Real.exp (-γ*n)) * ‖rightEnd‖)) := by
      exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hpw (norm_nonneg _))) (norm_nonneg _))) (norm_nonneg _)
    _ = W q * (C * Real.exp (-γ*n)) := by unfold W; ring
    _ ≤ (W (toMixed p)+1) * (C * Real.exp (-γ*n)) :=
      mul_le_mul_of_nonneg_right (le_of_lt hle) (by positivity)
    _ = _ := by
      rw [mul_assoc ((W (toMixed p)+1)*C),← Real.exp_add]
      push_cast
      rw [show γ + -γ * ((n:ℝ)+1) = -γ*n by ring]
      ring

#print axioms mixed_continuous
#print axioms step_at
#print axioms pressure_real
#print axioms regular
#print axioms uniform_error
end XXZ.AnnalsGibbs.Original.Propagation
end
