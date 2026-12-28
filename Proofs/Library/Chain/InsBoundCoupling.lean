import InsBound
import LinkSlope
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Analyticity in the coupling at zero field. We first differentiate
the integral over the interior records. For the exterior variables we
apply the Schwarz estimate twice, as in LinkSlope and Coupling, to
show the divided differences are Cauchy in the L² norm. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass
open Filter Metric Set MeasureTheory
open scoped Topology Classical Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000
variable {d : ℕ} (D : Data d) (X : Physical d)

private theorem dslope_bound {f : ℂ → ℂ} {b x : ℂ} {M : ℝ}
    (hf : DifferentiableOn ℂ f (ball b 1))
    (hm : ∀ a ∈ ball b 1, ‖f a‖ ≤ M) (hx : x ∈ ball b 1) :
    ‖dslope f b x‖ ≤ 2*M := by
  have hmap : MapsTo f (ball b 1) (closedBall (f b) (2*M)) := by
    intro a ha
    rw [mem_closedBall,dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hm a ha) (hm b (mem_ball_self one_pos)))
  simpa only [div_one] using Complex.norm_dslope_le_div_of_mapsTo_ball hf hmap hx

private theorem slope_bound {f : ℂ → ℂ} {b x y : ℂ} {M : ℝ}
    (hf : DifferentiableOn ℂ f (ball b 1))
    (hm : ∀ a ∈ ball b 1, ‖f a‖ ≤ M) (hx : x ∈ ball b 1) (hy : y ∈ ball b 1)
    (hnx : x ≠ b) (hny : y ≠ b) :
    ‖slope f b x - slope f b y‖ ≤ 4 * M * (‖x - b‖ + ‖y - b‖) := by
  let g := dslope f b
  have hg : DifferentiableOn ℂ g (ball b 1) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ one_pos)).mpr hf
  have hgm (a : ℂ) (ha : a ∈ ball b 1) : ‖g a‖ ≤ 2*M := dslope_bound hf hm ha
  have hgmap : MapsTo g (ball b 1) (closedBall (g b) (4*M)) := by
    intro a ha
    rw [mem_closedBall,dist_eq_norm,show 4*M = 2*M + 2*M by ring]
    exact (norm_sub_le _ _).trans (add_le_add (hgm a ha) (hgm b (mem_ball_self one_pos)))
  have hd (a : ℂ) (ha : a ∈ ball b 1) : dist (g a) (g b) ≤ 4*M * ‖a-b‖ := by
    simpa only [div_one,dist_eq_norm] using
      Complex.dist_le_div_mul_dist_of_mapsTo_ball hg hgmap ha
  rw [← dslope_of_ne _ hnx, ← dslope_of_ne _ hny, ← dist_eq_norm, mul_add]
  exact (dist_triangle_right (g x) (g y) (g b)).trans (add_le_add (hd x hx) (hd y hy))

private theorem integral_diff {α : Type} [MeasurableSpace α] {μ : Measure α}
    {f : ℂ → α → ℂ} {M : α → ℝ} {b : ℂ}
    (hi : ∀ a, Integrable (f a) μ) (hd : ∀ p, Differentiable ℂ (fun a => f a p))
    (hm : ∀ a ∈ ball b 1, ∀ p, ‖f a p‖ ≤ M p) (hM : Integrable M μ) :
    DifferentiableAt ℂ (fun a => ∫ p, f a p ∂μ) b := by
  let g (a : ℂ) (p : α) := slope (fun c => f c p) b a
  let F (p : α) := deriv (fun c => f c p) b
  have hc : Tendsto (fun a => ∫ p, g a p ∂μ) (𝓝[≠] b) (𝓝 (∫ p, F p ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun p => 2*M p)
      (.of_forall fun a => ?_) ?_ (hM.const_mul 2) (.of_forall fun p => ?_)
    · simp only [g, slope_def_module]
      exact ((hi a).sub (hi b)).aestronglyMeasurable.const_smul (a-b)⁻¹
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (ball_mem_nhds b one_pos)] with a ha ha'
      refine .of_forall fun p => ?_
      unfold g
      rw [← dslope_of_ne _ (show a ≠ b from ha)]
      exact dslope_bound (hd p).differentiableOn (fun x hx => hm x hx p) ha'
    · exact hasDerivAt_iff_tendsto_slope.mp (hd p b).hasDerivAt
  refine (hasDerivAt_iff_tendsto_slope.mpr (hc.congr' (.of_forall fun a => ?_))).differentiableAt
  simp only [g,slope_def_module]
  rw [integral_smul, integral_sub (hi a) (hi b)]

private theorem term_zero_bound {a : ℂ} {R : ℝ} (ha : ‖a‖ ≤ R) (Δ : ℂ)
    (x : Bits d) (p : Sample d) :
    ‖term D X a 0 Δ x p‖ ≤ (Real.exp (R*‖Δ‖))^(d+1) * ‖term D X R 0 0 x p‖ := by
  have hr := (norm_nonneg _).trans ha
  have hr' : ‖(R:ℂ)‖ = R := by rw [Complex.norm_real,Real.norm_of_nonneg hr]
  have hi (u : Set.Icc (0:ℝ) 1) : ‖Complex.exp (-(a * Δ * (u.val : ℂ)))‖ ≤
      Real.exp (R*‖Δ‖) := by
    rw [Complex.norm_exp,Real.exp_le_exp]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_neg,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg u.property.1]
    exact (mul_le_of_le_one_right (by positivity) u.property.2).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have hprod : (∏ i, ‖Complex.exp (-(a * Δ * ((D.interaction x p i).val : ℂ)))‖) ≤
      (Real.exp (R*‖Δ‖))^d := by
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ =>
      hi (D.interaction x p i))).trans_eq ?_
    simp
  have hrec : (∏ j, ‖a‖ ^ (p.2 j).events.length) ≤ ∏ j, R ^ (p.2 j).events.length :=
    Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun _ _ => pow_le_pow_left₀ (norm_nonneg _) ha _)
  have hend : ‖endWeight a p.1.2‖ ≤ ‖endWeight R p.1.2‖ := by
    simp only [endWeight,norm_mul,norm_pow,hr']
    gcongr
  by_cases h : legal p.1.1 ∧ legal p.1.2 ∧ D.allow x p
  · simp only [term,ite_eq_left h,entry,ite_self,zero_sub,mul_zero,zero_mul,neg_zero,Complex.exp_zero,
      Finset.prod_const_one,mul_one,one_mul,norm_mul,norm_prod,norm_pow,hr',pow_succ]
    refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)) hrec
      (by positivity) (by positivity)) (mul_le_mul (hi (D.last x p)) hend (norm_nonneg _)
      (Real.exp_pos _).le) (by positivity) (by positivity)).trans_eq ?_
    ring
  · simp [term,h]

theorem kernel_differentiable (Δ : ℂ) (p : Triple × Triple) :
    Differentiable ℂ (fun a => kernel D X a 0 Δ p) := by
  intro b
  let R := ‖b‖ + 1
  unfold kernel
  refine DifferentiableAt.fun_sum fun x _ => ?_
  refine integral_diff (f := fun a B => term D X a 0 Δ x (p,B))
    (fun a => term_integrable D X a 0 Δ x p) (fun B => ?_)
    (fun a ha B => term_zero_bound D X (norm_lt_of_mem_ball ha).le Δ x (p,B))
    ((term_integrable D X R 0 0 x p).norm.const_mul _)
  by_cases h : legal p.1 ∧ legal p.2 ∧ D.allow x (p,B)
  · simp only [term,ite_eq_left h,entry,endWeight,ite_self]
    fun_prop
  · simp only [term,ite_eq_right h]
    exact differentiable_const _

private abbrev KSpace := Lp ℂ 2 (siteLaw.prod siteLaw)
private def vector (Δ a : ℂ) : KSpace := (kernel_L2 D X a 0 Δ).toLp _

private theorem vector_slope (Δ b a : ℂ) :
    ⇑(slope (vector D X Δ) b a) =ᵐ[siteLaw.prod siteLaw]
      fun p => slope (fun y => kernel D X y 0 Δ p) b a := by
  rw [slope_def_module]
  filter_upwards [Lp.coeFn_smul (a-b)⁻¹ (vector D X Δ a - vector D X Δ b),
    Lp.coeFn_sub (vector D X Δ a) (vector D X Δ b),
    (kernel_L2 D X a 0 Δ).coeFn_toLp,(kernel_L2 D X b 0 Δ).coeFn_toLp]
    with p h1 h2 h3 h4
  rw [h1,Pi.smul_apply,h2,Pi.sub_apply,slope_def_module]
  exact congrArg ((a-b)⁻¹ • ·) (congrArg₂ (· - ·) h3 h4)

private theorem vector_diff (Δ : ℂ) : Differentiable ℂ (vector D X Δ) := by
  intro b
  let R := ‖b‖ + 1
  let U := factor d R (R*‖Δ‖) X • exterior R
  have hU : MemLp U 2 (siteLaw.prod siteLaw) := (exterior_L2 R).const_smul _
  let V := hU.toLp _
  have hm (a : ℂ) (ha : a ∈ ball b 1) (p : Triple × Triple) :
      ‖kernel D X a 0 Δ p‖ ≤ U p := by
    apply kernel_bound D X (norm_lt_of_mem_ball ha).le
    rw [norm_zero,zero_add,norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_lt_of_mem_ball ha).le (norm_nonneg _)
  have hc : Cauchy (map (slope (vector D X Δ) b) (𝓝[≠] b)) := by
    rw [IsUniformAddGroup.cauchy_map_iff_tendsto]
    refine ⟨inferInstance,tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
    have ha : Tendsto (fun a : ℂ => ‖a - b‖) (𝓝[≠] b) (𝓝 0) := by
      simpa using ((show Tendsto (fun a : ℂ => a) (𝓝[≠] b) (𝓝 b) from
        nhdsWithin_le_nhds).sub_const b).norm
    have hb : Tendsto (fun a : ℂ × ℂ =>
        4 * (‖a.1-b‖ + ‖a.2-b‖) * ‖V‖)
        ((𝓝[≠] b) ×ˢ (𝓝[≠] b)) (𝓝 0) := by
      simpa [Function.comp_def] using
        (((ha.comp tendsto_fst).add (ha.comp tendsto_snd)).const_mul 4).mul_const ‖V‖
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (.of_forall fun _ => norm_nonneg _) ?_
    have he : ∀ᶠ x in 𝓝[≠] b, x ≠ b ∧ x ∈ ball b 1 :=
      (show ∀ᶠ x in 𝓝[≠] b, x ≠ b from self_mem_nhdsWithin).and
        (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ one_pos))
    refine eventually_prod_iff.mpr ⟨_,he,_,he,?_⟩
    intro x hx y hy
    let c := 4 * (‖x-b‖ + ‖y-b‖)
    have hp : 0 ≤ c := by unfold c; positivity
    have hv : ‖c • V‖ = c * ‖V‖ := by rw [norm_smul,Real.norm_of_nonneg hp]
    refine le_trans (Lp.norm_le_norm_of_ae_le ?_) hv.le
    filter_upwards [Lp.coeFn_sub (slope (vector D X Δ) b x) (slope (vector D X Δ) b y),
      vector_slope D X Δ b x,vector_slope D X Δ b y,Lp.coeFn_smul c V,hU.coeFn_toLp]
      with p hs h1 h2 h3 h4
    rw [hs,Pi.sub_apply,h1,h2,h3,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs]
    refine (slope_bound (kernel_differentiable D X Δ p).differentiableOn
      (fun a ha => hm a ha p) hx.2 hy.2 hx.1 hy.1).trans ((le_abs_self _).trans' ?_)
    change _ ≤ c * (hU.toLp U) p
    rw [h4,mul_right_comm]
  obtain ⟨v,hv⟩ := cauchy_map_iff_exists_tendsto.mp hc
  exact (hasDerivAt_iff_tendsto_slope.mpr (show
    Tendsto (slope (vector D X Δ) b) (𝓝[≠] b) (𝓝 v) from hv)).differentiableAt

theorem analytic_coupling_zero (Δ b : ℂ) :
    AnalyticAt ℂ (fun a => operator D X a 0 Δ) b := by
  let L : KSpace →L[ℂ] (H →L[ℂ] H) := HilbertSchmidt.integralKernelCLM
  have he : (fun a => operator D X a 0 Δ) = L ∘ vector D X Δ := by
    funext a
    exact HilbertSchmidt.integralKernelL_congr _ (Lp.memLp (vector D X Δ a))
      (kernel_L2 D X a 0 Δ).coeFn_toLp.symm
  rw [he]
  exact (L.analyticAt _).comp ((vector_diff D X Δ).analyticAt b)

#print axioms analytic_coupling_zero
end XXZ.AnnalsGibbs.Original.Insertion
