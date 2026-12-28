import LocalPressure
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Differentiate the local partition expansion. For the prefactor we
apply Mathlib's TendstoLocallyUniformlyOn.deriv twice, on a common open ball
(Lean/Mathlib v4.36.0, fc4f59e577feb1a4956671bc04ac18aaaf8cd842, Apache-2.0).
Its limiting value is nonzero at the centre, so its contribution to the
second logarithmic derivative stays bounded as the length increases. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original
open Filter
open scoped Topology
variable {b Δ z : ℝ} {p A : ℂ → ℂ}

theorem prefactor_analytic (b Δ : ℝ) (n : ℕ) {w : ℂ} (hp : AnalyticAt ℂ p w) :
    AnalyticAt ℂ (prefactor b Δ p n) w :=
  (complexFreeZ_analytic b Δ n w (Set.mem_univ _)).div
    ((analyticAt_const (v := (n:ℂ))).mul hp).cexp' (Complex.exp_ne_zero _)

theorem Expansion.prefactor_limits (h : Expansion b Δ z p A) :
    Tendsto (fun n => prefactor b Δ p n z) atTop (𝓝 (A z)) ∧
    Tendsto (fun n => deriv (prefactor b Δ p n) (z : ℂ)) atTop (𝓝 (deriv A (z : ℂ))) ∧
    Tendsto (fun n => deriv (deriv (prefactor b Δ p n)) (z : ℂ)) atTop
      (𝓝 (deriv (deriv A) (z : ℂ))) := by
  obtain ⟨C,γ,_,hγ,he⟩ := h.est
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (he.and h.reg.eventually_analyticAt)
  let U := Metric.ball (z : ℂ) r
  have ho : IsOpen U := Metric.isOpen_ball
  have hz : (z : ℂ) ∈ U := Metric.mem_ball_self hr
  have hf (n : ℕ) (w : ℂ) (hw : w ∈ U) : AnalyticAt ℂ (prefactor b Δ p n) w :=
    prefactor_analytic b Δ n (hb hw).2
  have hc : TendstoUniformlyOn (prefactor b Δ p) A atTop U := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [(Gibbs.Centered.exp_decay C hγ).eventually (gt_mem_nhds hε),
      eventually_gt_atTop (0:ℕ)] with n hn hn'
    intro w hw
    rw [dist_comm,dist_eq_norm]
    exact ((hb hw).1 n hn').trans_lt hn
  have hd := hc.tendstoLocallyUniformlyOn.deriv
    (.of_forall fun n w hw => (hf n w hw).differentiableAt.differentiableWithinAt) ho
  have hdd := hd.deriv
    (.of_forall fun n w hw => (hf n w hw).deriv.differentiableAt.differentiableWithinAt) ho
  exact ⟨hc.tendsto_at hz,hd.tendsto_at hz,hdd.tendsto_at hz⟩

theorem Expansion.prefactor_logDeriv_limit (h : Expansion b Δ z p A) :
    Tendsto (fun n => deriv (logDeriv (prefactor b Δ p n)) (z : ℂ)) atTop
      (𝓝 (deriv (logDeriv A) (z : ℂ))) := by
  obtain ⟨h₀,h₁,h₂⟩ := h.prefactor_limits
  have hc := ((h₂.mul h₀).sub (h₁.mul h₁)).div (h₀.pow 2) (pow_ne_zero 2 h.ne)
  rw [logDeriv,deriv_div h.amp.deriv.differentiableAt h.amp.differentiableAt h.ne]
  refine hc.congr' ?_
  filter_upwards [h₀.eventually_ne h.ne] with n hn
  have hf := prefactor_analytic b Δ n h.reg
  rw [Pi.div_apply, logDeriv, deriv_div hf.deriv.differentiableAt hf.differentiableAt hn]

private theorem split_logDeriv (n : ℕ) (hp : AnalyticAt ℂ p (z : ℂ))
    (hn : prefactor b Δ p n z ≠ 0) :
    deriv (logDeriv (complexFreeZ b Δ n)) (z : ℂ) =
      deriv (logDeriv (prefactor b Δ p n)) (z : ℂ) + (n : ℂ) * deriv (deriv p) (z : ℂ) := by
  let f := prefactor b Δ p n
  have hf : AnalyticAt ℂ f (z : ℂ) := prefactor_analytic b Δ n hp
  have he : complexFreeZ b Δ n = f * (fun w => Complex.exp ((n:ℂ) * p w)) := by
    funext w
    rw [Pi.mul_apply,show f w = prefactor b Δ p n w from rfl,prefactor,div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
  have hl : logDeriv (complexFreeZ b Δ n) =ᶠ[𝓝 (z : ℂ)]
      fun w => logDeriv f w + (n:ℂ) * deriv p w := by
    filter_upwards [hf.continuousAt.eventually_ne hn, hf.eventually_analyticAt,
      hp.eventually_analyticAt] with w hw hf' hp'
    have hd : DifferentiableAt ℂ (fun u => (n:ℂ) * p u) w :=
      hp'.differentiableAt.const_mul _
    rw [he,logDeriv_mul (g := fun u => Complex.exp ((n:ℂ) * p u)) w hw
      (Complex.exp_ne_zero _) hf'.differentiableAt hd.cexp]
    congr 1
    rw [logDeriv_apply,deriv_cexp hd,deriv_const_mul_field,
      mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  have hd : DifferentiableAt ℂ (logDeriv f) (z : ℂ) :=
    hf.deriv.differentiableAt.div hf.differentiableAt hn
  rw [hl.deriv_eq,deriv_fun_add hd (hp.deriv.differentiableAt.const_mul _),
    deriv_const_mul_field]

/-- Remove the prefactor after dividing the second logarithmic derivative
by the chain length. Only the local expansion is required. -/
theorem Expansion.variance_limit (h : Expansion b Δ z p A) :
    Tendsto (fun n : ℕ => deriv (fun w => deriv (complexFreeZ b Δ n) w / complexFreeZ b Δ n w)
      (z : ℂ) / n) atTop (𝓝 (deriv (deriv p) (z : ℂ))) := by
  have hc := (h.prefactor_logDeriv_limit.mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ))).add_const
    (deriv (deriv p) (z : ℂ))
  rw [mul_zero,zero_add] at hc
  refine hc.congr' ?_
  filter_upwards [h.prefactor_limits.1.eventually_ne h.ne,
    eventually_gt_atTop (0:ℕ)] with n hn hn'
  change _ = deriv (logDeriv (complexFreeZ b Δ n)) (z : ℂ) / (n : ℂ)
  rw [split_logDeriv n h.reg hn, add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn'.ne'),
    div_eq_mul_inv]

end XXZ.AnnalsGibbs.Original
