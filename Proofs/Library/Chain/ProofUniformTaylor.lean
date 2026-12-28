import ProofUniformBranch

/-! Parameter-dependent version of GaussTaylor.lean, retaining the original
two integrations of a derivative bound (quadratic_remainder is private). -/
noncomputable section
open Filter Metric Real
open scoped Topology
namespace XXZ.AnnalsGibbs.Original.Uniform
open Gibbs.Bond
set_option maxHeartbeats 900000
variable {f : ℂ → ℂ} {v z ε : ℝ}

private theorem quadratic_remainder {x h : ℂ} (hε : 0 < ε)
    (hball : ∀ w ∈ closedBall x ‖h‖,
      AnalyticAt ℂ f w ∧ ‖deriv (deriv f) w - (v : ℂ)‖ ≤ ε) :
    ‖f (x + h) - f x - h * deriv f x - (v : ℂ) / 2 * h^2‖ ≤ ε * ‖h‖^2 := by
  let s := closedBall x ‖h‖
  let g (w : ℂ) := deriv f w - (v : ℂ) * w
  let r (w : ℂ) := f w - f x - (w - x) * deriv f x - (v : ℂ) / 2 * (w - x)^2
  have hs : Convex ℝ s := convex_closedBall _ _
  have hx : x ∈ s := mem_closedBall_self (norm_nonneg h)
  have hy : x + h ∈ s := by simp [s, mem_closedBall, dist_eq_norm]
  have hg (w : ℂ) (hw : w ∈ s) :
      HasDerivWithinAt g (deriv (deriv f) w - (v : ℂ)) s w := by
    have hg' := (hball w hw).1.deriv.differentiableAt.hasDerivAt
    have hg₀ := (hg'.sub ((hasDerivAt_id' w).const_mul (v : ℂ))).hasDerivWithinAt (s := s)
    rw [mul_one] at hg₀
    exact hg₀
  have hg_bound (w : ℂ) (hw : w ∈ s) : ‖g w - g x‖ ≤ ε * ‖h‖ := by
    refine (hs.norm_image_sub_le_of_norm_hasDerivWithin_le hg
      (fun y hy => (hball y hy).2) hx hw).trans (mul_le_mul_of_nonneg_left ?_ hε.le)
    simpa only [s, mem_closedBall, dist_eq_norm] using hw
  have hr (w : ℂ) (hw : w ∈ s) : HasDerivWithinAt r (g w - g x) s w := by
    have hw' := (hasDerivAt_id' w).sub_const x
    have hf := (hball w hw).1.differentiableAt.hasDerivAt
    have hr' := (((hf.sub_const (f x)).sub (hw'.mul_const (deriv f x))).sub
      ((hw'.mul hw').const_mul ((v : ℂ) / 2)))
    simp only [r, pow_two]
    convert hr'.hasDerivWithinAt using 1
    unfold g
    ring
  simpa [r, pow_two, mul_assoc] using
    hs.norm_image_sub_le_of_norm_hasDerivWithin_le hr hg_bound hx hy

variable {q : Pair} {p A : Pair → ℂ → ℂ} {Q : ℕ → Pair} {Z : ℕ → ℝ} {L : ℕ → ℕ}

def varianceAt (q : Pair) (z : ℝ) := deriv (deriv (pressure q.2 q.1)) z

theorem Family.taylor (ha : Family q z p A) (hQ : Tendsto Q atTop (𝓝 q))
    (hZ : Tendsto Z atTop (𝓝 z)) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ θ : ℝ, |θ| ≤ δ →
      ‖fourierIncrement (p (Q n)) (Z n) θ + ((varianceAt q z * θ^2 / 2 : ℝ) : ℂ)‖ ≤ ε * θ^2 := by
  let v := varianceAt q z
  have he : ∀ᶠ x : Pair × ℂ in 𝓝 (q,(z:ℂ)),
      AnalyticAt ℂ (p x.1) x.2 ∧ ‖deriv (deriv (p x.1)) x.2 - (v : ℂ)‖ ≤ ε := by
    filter_upwards [ha.reg,ha.curvature.eventually (ball_mem_nhds _ hε)] with x hx h
    exact ⟨hx.2, by simpa only [dist_eq_norm,v,varianceAt] using h.le⟩
  obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp he
  have hx : Tendsto (fun n => (Q n,(Z n:ℂ))) atTop (𝓝 (q,(z:ℂ))) :=
    hQ.prodMk_nhds ((Complex.continuous_ofReal.tendsto z).comp hZ)
  refine ⟨r/3,by positivity,?_⟩
  filter_upwards [hx.eventually (ball_mem_nhds _ (by positivity : 0 < r/3))] with n hn θ hθ
  let h := Complex.I * (θ : ℂ)
  have hnorm : ‖h‖ = |θ| := by simp [h]
  have hball : ∀ w ∈ closedBall (Z n : ℂ) ‖h‖,
      AnalyticAt ℂ (p (Q n)) w ∧ ‖deriv (deriv (p (Q n))) w - (v : ℂ)‖ ≤ ε := by
    intro w hw
    refine hsub (y:=(Q n,w)) ?_
    apply lt_of_le_of_lt (dist_triangle _ (Q n,(Z n:ℂ)) _)
    rw [mem_closedBall,hnorm] at hw
    have hdist : dist (Q n,w) (Q n,(Z n:ℂ)) ≤ r/3 := by
      rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
      exact hw.trans hθ
    exact (add_lt_add_of_le_of_lt hdist hn).trans (by linarith)
  have hq := quadratic_remainder hε hball
  rw [hnorm, sq_abs] at hq
  have hpow : h^2 = -(θ : ℂ)^2 := by simp [h, mul_pow, Complex.I_sq]
  rw [hpow] at hq
  unfold fourierIncrement
  convert hq using 2
  unfold h v
  push_cast
  ring

theorem Family.central (ha : Family q z p A) (hQ : Tendsto Q atTop (𝓝 q))
    (hZ : Tendsto Z atTop (𝓝 z)) (hv : 0 < varianceAt q z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ θ : ℝ, |θ| ≤ δ → ∀ n : ℕ,
      ‖Complex.exp ((n : ℂ) * fourierIncrement (p (Q j)) (Z j) θ)‖ ≤
        exp (-(varianceAt q z / 4) * n * θ^2) := by
  let v := varianceAt q z
  obtain ⟨δ,hδ,hb⟩ := ha.taylor hQ hZ (show 0 < v / 4 by unfold v; positivity)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hb] with j hj θ hθ n
  have h := (Complex.re_le_norm _).trans (hj θ hθ)
  rw [Complex.add_re, Complex.ofReal_re] at h
  rw [Complex.norm_exp, exp_le_exp, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero]
  have hr : (fourierIncrement (p (Q j)) (Z j) θ).re ≤ -(v / 4) * θ^2 := by
    unfold v at *
    linarith
  rw [mul_comm (-(varianceAt q z / 4)), mul_assoc]
  exact mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)

theorem Family.exponent_limit (ha : Family q z p A) (hQ : Tendsto Q atTop (𝓝 q))
    (hZ : Tendsto Z atTop (𝓝 z)) (hL : Tendsto L atTop atTop) (t : ℝ) :
    Tendsto (fun n : ℕ => (L n : ℂ) * fourierIncrement (p (Q n)) (Z n) (t / √(L n : ℝ)))
      atTop (𝓝 ((-varianceAt q z * t^2 / 2 : ℝ) : ℂ)) := by
  let v := varianceAt q z
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hb⟩ := ha.taylor hQ hZ (show 0 < ε / (t^2 + 1) by positivity)
  have ht : Tendsto (fun n : ℕ => t / √(L n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hL))
  filter_upwards [hL.eventually (eventually_gt_atTop 0),hb,ht.eventually (ball_mem_nhds _ hδ)]
    with n hn hbn hθ
  let θ := t / √(L n : ℝ)
  have h : ‖fourierIncrement (p (Q n)) (Z n) θ + ((v * θ^2 / 2 : ℝ) : ℂ)‖ ≤
      ε / (t^2 + 1) * θ^2 := hbn θ (by simpa only [θ, Real.dist_eq, sub_zero] using hθ.le)
  have hn' : 0 < (L n : ℝ) := by exact_mod_cast hn
  have hsq : (L n : ℝ) * θ^2 = t^2 := by
    unfold θ
    rw [div_pow, sq_sqrt hn'.le]
    field_simp
  have hp : (L n : ℂ) * ((v * θ^2 / 2 : ℝ) : ℂ) = ((v * t^2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← hsq]
    congr 1
    ring
  rw [dist_eq_norm]
  change ‖(L n : ℂ) * fourierIncrement (p (Q n)) (Z n) θ - ((-v * t^2 / 2 : ℝ) : ℂ)‖ < ε
  rw [show (L n : ℂ) * fourierIncrement (p (Q n)) (Z n) θ - ((-v * t^2 / 2 : ℝ) : ℂ) =
      (L n : ℂ) * (fourierIncrement (p (Q n)) (Z n) θ + ((v * θ^2 / 2 : ℝ) : ℂ)) by
    rw [mul_add, hp]
    push_cast
    ring]
  rw [norm_mul, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left h hn'.le).trans_lt ?_
  rw [mul_left_comm, hsq, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  linarith


#print axioms Family.central
#print axioms Family.exponent_limit
end XXZ.AnnalsGibbs.Original.Uniform
end
