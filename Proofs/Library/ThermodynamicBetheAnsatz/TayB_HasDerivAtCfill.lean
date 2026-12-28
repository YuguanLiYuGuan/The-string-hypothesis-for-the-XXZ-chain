import AnnalsGibbs.ClaudeTBATayA
import AnnalsGibbs.ClaudeTBAGapA

/-!
The comparison of (4.12) with the integral equation (4.2), coefficient by coefficient (07_thermal.tex:88-109).

Let L(β) = δl and H(β) = h(l⁰ + δl) - h(l⁰) be the logarithmic differences for n temperature pairs, as bounded continuous
functions of row and rapidity, with L = 𝒦H + Σ_i e(β_i).  If e(0) = 0 and e'(0) = 4πg e_1 s, as in (4.13), then the derivatives of
L and H at β = 0 of order at most one in each variable are those of l(b) - l⁰ and h(l(b)) - h(l⁰) at b = β_1 + ⋯ + β_n, where l(b)
is the solution of (4.2).  The difference D = L - (l(b) - l⁰) satisfies D = 𝒦(QD) + S, where Q is the mean of q = h' on the
segment between the two arguments and S = Σ_i (e(β_i) - β_i e'(0)); this is `Null.core` with q⁰ = q(l⁰).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Topology Real BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA
namespace Taylor

/-! ### The increment of a function along a segment -/

section Factor
variable {Ω : Type*} [TopologicalSpace Ω] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `differentiableAt_toB` at all points near the centre. -/
theorem eventually_toB {α W : Type*} [TopologicalSpace α] [NormedAddCommGroup W] [NormedSpace ℂ W] {f : E → α → W} {c : E}
    {r M : ℝ} (hr : 0 < r) (hc : ∀ z ∈ ball c r, Continuous (f z)) (hM : ∀ z ∈ ball c r, ∀ a, ‖f z a‖ ≤ M)
    (hd : ∀ a, DifferentiableOn ℂ (fun z => f z a) (ball c r)) : ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ (fun z => toB (f z)) z := by
  filter_upwards [ball_mem_nhds c (half_pos hr)] with z hz
  have h1 : ball z (r/2) ⊆ ball c r := fun w hw => by
    rw [mem_ball] at *; linarith [dist_triangle w z c]
  exact differentiableAt_toB (half_pos hr) (fun w hw => hc w (h1 hw)) (fun w hw => hM w (h1 hw)) fun a => (hd a).mono h1

section Mean
variable [FirstCountableTopology Ω]

theorem mean_cont (g : (Ω × ℝ) →ᵇ ℂ) : Continuous fun ω => ∫ θ in (0:ℝ)..1, g (ω, θ) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun ω θ => g (ω, θ)) g.continuous 0 1

theorem mean_le (g : (Ω × ℝ) →ᵇ ℂ) (ω : Ω) : ‖∫ θ in (0:ℝ)..1, g (ω, θ)‖ ≤ ‖g‖ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := ‖g‖) (f := fun θ => g (ω, θ))
    fun θ _ => g.norm_coe_le_norm _
  simpa using h

theorem mean_int (g : (Ω × ℝ) →ᵇ ℂ) (ω : Ω) : IntervalIntegrable (fun θ => g (ω, θ)) volume 0 1 :=
  (g.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _

/-- The mean over θ ∈ [0,1] as a bounded operator. -/
def mean : ((Ω × ℝ) →ᵇ ℂ) →L[ℂ] (Ω →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun g => .ofNormedAddCommGroup (fun ω => ∫ θ in (0:ℝ)..1, g (ω, θ)) (mean_cont g) ‖g‖ (mean_le g)
      map_add' := fun f g => by ext ω; exact intervalIntegral.integral_add (mean_int f ω) (mean_int g ω)
      map_smul' := fun c g => by ext ω; exact intervalIntegral.integral_const_mul c fun θ => g (ω, θ) } 1 fun g => by
        rw [one_mul]
        exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg _) (mean_le g)

theorem mean_apply (g : (Ω × ℝ) →ᵇ ℂ) (ω : Ω) : mean g ω = ∫ θ in (0:ℝ)..1, g (ω, θ) := rfl

/-- Let φ be holomorphic with bounded derivative φ' on the strip |Im w| < ρ, and let U, V be holomorphic families of bounded
continuous functions with ‖U‖, ‖V‖ < ρ.  Then φ(l + U) - φ(l + V) = Q (U - V) with a holomorphic family Q, namely
Q = ∫_0^1 φ'(l + V + θ(U - V)) dθ, and Q = φ'(l + V) where U = V. -/
theorem factor {φ φ' : ℂ → ℂ} {ρ C : ℝ} (h1 : ∀ w : ℂ, |w.im| < ρ → HasDerivAt φ (φ' w) w) (hC : ∀ w : ℂ, |w.im| < ρ → ‖φ' w‖ ≤ C)
    {l : Ω → ℝ} (hl : Continuous l) {U V : E → Ω →ᵇ ℂ} {c : E} (hU : ∀ᶠ β in 𝓝 c, DifferentiableAt ℂ U β)
    (hV : ∀ᶠ β in 𝓝 c, DifferentiableAt ℂ V β) (hU0 : ‖U c‖ < ρ) (hV0 : ‖V c‖ < ρ) :
    ∃ Q : E → Ω →ᵇ ℂ, (∀ᶠ β in 𝓝 c, DifferentiableAt ℂ Q β) ∧ (U c = V c → ∀ ω, Q c ω = φ' (l ω + V c ω)) ∧
      ∀ᶠ β in 𝓝 c, ∀ ω, φ (l ω + U β ω) - φ (l ω + V β ω) = Q β ω * (U β ω - V β ω) := by
  have hSo : IsOpen {w : ℂ | |w.im| < ρ} := isOpen_lt (by fun_prop) continuous_const
  have hφ' : DifferentiableOn ℂ φ' {w : ℂ | |w.im| < ρ} := by
    have hd : DifferentiableOn ℂ φ {w : ℂ | |w.im| < ρ} := fun w hw => (h1 w hw).differentiableAt.differentiableWithinAt
    exact (hd.deriv hSo).congr fun w hw => (h1 w hw).deriv.symm
  obtain ⟨r, hr, hr1⟩ : ∃ r > 0, ∀ β ∈ ball c r, DifferentiableAt ℂ U β ∧ DifferentiableAt ℂ V β ∧ ‖U β‖ < ρ ∧ ‖V β‖ < ρ :=
    Metric.eventually_nhds_iff_ball.1 (hU.and (hV.and ((hU.self_of_nhds.continuousAt.norm.eventually (gt_mem_nhds hU0)).and
      (hV.self_of_nhds.continuousAt.norm.eventually (gt_mem_nhds hV0)))))
  obtain ⟨cl, hcl⟩ : ∃ cl : ℝ → ℝ, cl = fun θ => max 0 (min θ 1) := ⟨_, rfl⟩
  have hcl0 : ∀ θ, 0 ≤ cl θ ∧ cl θ ≤ 1 := fun θ => by
    rw [hcl]; exact ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hclc : Continuous cl := by rw [hcl]; fun_prop
  have hcl1 : ∀ θ ∈ Icc (0:ℝ) 1, cl θ = θ := fun θ hθ => by
    rw [hcl]; simp [min_eq_left hθ.2, max_eq_right hθ.1]
  obtain ⟨w, hw⟩ : ∃ w : E → Ω × ℝ → ℂ, w = fun β p => l p.1 + V β p.1 + (cl p.2 : ℂ) * (U β p.1 - V β p.1) := ⟨_, rfl⟩
  have him : ∀ β ∈ ball c r, ∀ p, |(w β p).im| < ρ := fun β hβ p => by
    obtain ⟨-, -, h2, h3⟩ := hr1 β hβ
    have h4 : |(U β p.1).im| < ρ := ((Complex.abs_im_le_norm _).trans ((U β).norm_coe_le_norm _)).trans_lt h2
    have h5 : |(V β p.1).im| < ρ := ((Complex.abs_im_le_norm _).trans ((V β).norm_coe_le_norm _)).trans_lt h3
    obtain ⟨h6, h7⟩ := hcl0 p.2
    have e : (w β p).im = (1 - cl p.2) * (V β p.1).im + cl p.2 * (U β p.1).im := by
      rw [hw]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.sub_im, Complex.sub_re]
      ring
    rw [e]
    rw [abs_lt] at h4 h5 ⊢
    constructor <;> rcases h6.eq_or_lt with h8 | h8
    · rw [← h8]; linarith
    · nlinarith
    · rw [← h8]; linarith
    · nlinarith
  have hwc : ∀ β, Continuous (w β) := fun β => by
    rw [hw]
    exact ((Complex.continuous_ofReal.comp (hl.comp continuous_fst)).add ((V β).continuous.comp continuous_fst)).add
      ((Complex.continuous_ofReal.comp (hclc.comp continuous_snd)).mul (((U β).continuous.comp continuous_fst).sub
        ((V β).continuous.comp continuous_fst)))
  have hfc : ∀ β ∈ ball c r, Continuous fun p => φ' (w β p) := fun β hβ => continuous_iff_continuousAt.2 fun p =>
    ContinuousAt.comp (g := φ') (f := w β) (hφ'.differentiableAt (hSo.mem_nhds (him β hβ p))).continuousAt (hwc β).continuousAt
  have hfM : ∀ β ∈ ball c r, ∀ p, ‖φ' (w β p)‖ ≤ C := fun β hβ p => hC _ (him β hβ p)
  have hev : ∀ (F : E → Ω →ᵇ ℂ) β ω, DifferentiableAt ℂ F β → DifferentiableAt ℂ (fun β => F β ω) β := fun F β ω h =>
    (BoundedContinuousFunction.evalCLM ℂ ω : (Ω →ᵇ ℂ) →L[ℂ] ℂ).differentiableAt.comp β h
  have hfd : ∀ p, DifferentiableOn ℂ (fun β => φ' (w β p)) (ball c r) := fun p β hβ => by
    obtain ⟨h2, h3, -, -⟩ := hr1 β hβ
    have h4 : DifferentiableAt ℂ (fun β => w β p) β := by
      rw [hw]
      exact ((hev V β p.1 h3).const_add _).add (((hev U β p.1 h2).sub (hev V β p.1 h3)).const_mul _)
    exact (DifferentiableAt.comp (g := φ') (f := fun β => w β p) β (hφ'.differentiableAt (hSo.mem_nhds (him β hβ p)))
      h4).differentiableWithinAt
  have hQ : ∀ β ∈ ball c r, ∀ ω, mean (toB fun p => φ' (w β p)) ω = ∫ θ in (0:ℝ)..1, φ' (l ω + V β ω + θ * (U β ω - V β ω)) := by
    intro β hβ ω
    rw [mean_apply]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le zero_le_one] at hθ
    rw [toB_apply (hfc β hβ) (hfM β hβ), hw]
    simp only [hcl1 θ hθ]
  refine ⟨fun β => mean (toB fun p => φ' (w β p)), ?_, fun h ω => ?_, ?_⟩
  · filter_upwards [eventually_toB hr hfc hfM hfd] with β hβ
    exact (mean (Ω := Ω)).differentiableAt.comp β hβ
  · rw [hQ c (mem_ball_self hr) ω, h]
    simp
  · filter_upwards [ball_mem_nhds c hr] with β hβ ω
    rw [hQ β hβ ω, ← intervalIntegral.integral_mul_const]
    have h2 : ∀ θ ∈ uIcc (0:ℝ) 1, HasDerivAt (fun θ : ℝ => φ (l ω + V β ω + θ * (U β ω - V β ω)))
        (φ' (l ω + V β ω + θ * (U β ω - V β ω)) * (U β ω - V β ω)) θ := fun θ hθ => by
      rw [uIcc_of_le zero_le_one] at hθ
      have h3 := him β hβ (ω, θ)
      simp only [hw, hcl1 θ hθ] at h3
      have h4 : HasDerivAt (fun t : ℂ => (l ω + V β ω + t * (U β ω - V β ω) : ℂ)) (U β ω - V β ω) (θ:ℂ) := by
        simpa using ((hasDerivAt_id (θ:ℂ)).mul_const (U β ω - V β ω)).const_add (l ω + V β ω : ℂ)
      exact (HasDerivAt.comp (θ:ℂ) (h₂ := φ) (h1 _ h3) h4).comp_ofReal
    have h5 : IntervalIntegrable (fun θ : ℝ => φ' (l ω + V β ω + θ * (U β ω - V β ω)) * (U β ω - V β ω)) volume 0 1 := by
      have h6 : IntervalIntegrable (fun θ : ℝ => φ' (w β (ω, θ))) volume 0 1 :=
        ((hfc β hβ).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      refine (h6.congr fun θ hθ => ?_).mul_const _
      rw [uIoc_of_le zero_le_one] at hθ
      simp only [hw, hcl1 θ ⟨hθ.1.le, hθ.2⟩]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h2 h5]
    simp

end Mean
end Factor

/-- The complex continuation of q = h'. -/
def cfill (w : ℂ) : ℂ := Complex.exp w / (1 + Complex.exp w)

theorem cfill_ofReal (x : ℝ) : cfill x = fill x := by
  unfold cfill fill; push_cast; rfl

theorem norm_cfill_le {w : ℂ} (hw : |w.im| < π / 2) : ‖cfill w‖ ≤ 1 := by
  unfold cfill
  rw [norm_div]
  exact div_le_one_of_le₀ (norm_exp_le (w := w) hw.le) (norm_nonneg _)

theorem hasDerivAt_cfill {w : ℂ} (hw : |w.im| < π / 2) : HasDerivAt cfill (Complex.exp w / (1 + Complex.exp w) ^ 2) w := by
  have h0 := Complex.slitPlane_ne_zero (one_add_exp_slit (w := w) hw.le)
  have h := (Complex.hasDerivAt_exp w).div ((Complex.hasDerivAt_exp w).const_add 1) h0
  refine h.congr_deriv ?_
  congr 1; ring

theorem norm_dcfill_le {w : ℂ} (hw : |w.im| < π / 2) : ‖Complex.exp w / (1 + Complex.exp w) ^ 2‖ ≤ 1 := by
  have h1 : 1 ≤ ‖1 + Complex.exp w‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    have := exp_re_nonneg (w := w) hw.le
    simp only [Complex.add_re, Complex.one_re]
    linarith
  rw [norm_div, norm_pow]
  refine div_le_one_of_le₀ ?_ (by positivity)
  nlinarith [norm_exp_le (w := w) hw.le]

end Taylor

/-! ### The comparison -/

namespace Table
open Taylor
variable {Ω : Type*} [TopologicalSpace Ω] [FirstCountableTopology Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (D : Table Ω)

theorem zero_mem_domain : (0:ℂ) ∈ D.domain := by simpa using D.ofReal_mem_domain 0

theorem cbsol_zero : D.cbsol 0 = 0 := by
  ext ω
  have h := D.csol_le 0 ω
  rw [norm_zero, zero_mul] at h
  exact norm_le_zero_iff.1 h

/-- The increment of h along the solution, written with the principal logarithm. -/
theorem cincr_eq {β : ℂ} (hβ : β ∈ D.domain) (ω : Ω) : D.cincr β ω = csoft (D.l0 ω + D.cbsol β ω) - csoft (D.l0 ω) := by
  change tsoft (D.l0 ω + D.csol β ω) - soft (D.l0 ω) = csoft (D.l0 ω + D.csol β ω) - _
  rw [csoft_ofReal, tsoft_of_mem]
  change |((D.l0 ω : ℂ) + D.csol β ω).im| ≤ π / 2
  rw [Complex.add_im, Complex.ofReal_im, zero_add]
  exact (D.abs_im_csol_le β ω).trans (le_of_lt hβ)

theorem cbsol_eq (β : ℂ) (ω : Ω) : D.cbsol β ω = β * D.σ ω + ∫ y, D.cincr β y ∂D.κ ω := D.csol_eq β ω

/-- The linear equation v = 𝒦(q v) with |q| ≤ 1 has only the solution v = 0 among the bounded functions (Lemma 4.1). -/
theorem eq_zero_of_linear {K : (Ω →ᵇ ℂ) →L[ℂ] Ω →ᵇ ℂ} (hK : ∀ f ω, K f ω = ∫ y, f y ∂D.κ ω) {q : Ω →ᵇ ℂ} (hq : ∀ ω, ‖q ω‖ ≤ 1)
    (v : Ω →ᵇ ℂ) (h : v = K (q * v)) : v = 0 := by
  have h1 : (v : Ω → ℂ) = fun _ => 0 := by
    refine eq_of_norm_le D.absorbs (bm_of_cbcf v) (BM.const 0) fun ω => ?_
    simp only [sub_zero]
    have h2 : v ω = ∫ y, (q * v) y ∂D.κ ω := by rw [← hK, ← h]
    rw [h2]
    refine (norm_integral_le_integral_norm _).trans (kernel_mono (bm_of_cbcf _).norm (bm_of_cbcf v).norm (fun y => ?_) ω)
    rw [mul_apply, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hq y)
  ext ω; exact congrFun h1 ω

/-- **Comparison of (4.12) with (4.2)** (07_thermal.tex:88-97).  Let L(β), H(β) be holomorphic families of bounded functions near
β = 0 in n variables with L(0) = 0, H = h(l⁰ + L) - h(l⁰) and L = 𝒦H + Σ_i e_i(β_i), where e_i(0) = 0 and e_i'(0) = cσ.  Then
all derivatives at β = 0, of order at most one in each variable, of L and H are those of u(c(β_1 + ⋯ + β_n)) and
h(l⁰ + u(c(β_1 + ⋯ + β_n))) - h(l⁰), where u(β) = l - l⁰ is the solution of u = βσ + 𝒦(h(l⁰ + u) - h(l⁰)). -/
theorem null_sub_pairs {K : (Ω →ᵇ ℂ) →L[ℂ] Ω →ᵇ ℂ} (hK : ∀ f ω, K f ω = ∫ y, f y ∂D.κ ω) {n : ℕ} {L H : (Fin n → ℂ) → Ω →ᵇ ℂ}
    {e : Fin n → ℂ → Ω →ᵇ ℂ} {e' : Ω →ᵇ ℂ} {c : ℂ} (hL : ∀ᶠ β in 𝓝 0, DifferentiableAt ℂ L β) (hL0 : L 0 = 0)
    (hH : ∀ᶠ β in 𝓝 0, ∀ ω, H β ω = csoft (D.l0 ω + L β ω) - csoft (D.l0 ω))
    (hLH : ∀ᶠ β in 𝓝 0, L β = K (H β) + ∑ i, e i (β i)) (he0 : ∀ i, e i 0 = 0) (he : ∀ i, HasDerivAt (e i) e' 0)
    (he' : ∀ ω, e' ω = c * D.σ ω) :
    Null n (fun β => L β - D.cbsol (c * ∑ i, β i)) ∧ Null n (fun β => H β - D.cincr (c * ∑ i, β i)) := by
  have hsum : Differentiable ℂ fun β : Fin n → ℂ => c * ∑ i, β i :=
    (Differentiable.fun_sum fun i _ => differentiable_apply i).const_mul c
  have hs0 : c * ∑ i, (0 : Fin n → ℂ) i = 0 := by simp
  have hdom : ∀ᶠ β : Fin n → ℂ in 𝓝 0, c * ∑ i, β i ∈ D.domain :=
    (hsum.continuous.tendsto' 0 0 hs0).eventually (D.isOpen_domain.mem_nhds D.zero_mem_domain)
  have hW : ∀ᶠ β : Fin n → ℂ in 𝓝 0, DifferentiableAt ℂ (fun β : Fin n → ℂ => D.cbsol (c * ∑ i, β i)) β := by
    filter_upwards [hdom] with β hβ
    exact DifferentiableAt.comp (g := D.cbsol) (f := fun β : Fin n → ℂ => c * ∑ i, β i) β
      (D.cbsol_holomorphic.differentiableAt (D.isOpen_domain.mem_nhds hβ)) hsum.differentiableAt
  have hW0 : D.cbsol (c * ∑ i, (0 : Fin n → ℂ) i) = 0 := by rw [hs0, D.cbsol_zero]
  have hπ : (0:ℝ) < π / 2 := by positivity
  obtain ⟨Q, hQ, hQ0, hQe⟩ := factor (φ := csoft) (φ' := cfill) (ρ := π/2) (C := 1) (fun w hw => hasDerivAt_csoft (w := w) hw.le)
    (fun w hw => norm_cfill_le hw) D.l0_cont hL hW (by rwa [hL0, norm_zero]) (by rwa [hW0, norm_zero])
  have hQ1 : ∀ ω, ‖Q 0 ω‖ ≤ 1 := fun ω => by
    rw [hQ0 (by rw [hL0, hW0]) ω, hW0, FunLike.coe_zero, Pi.zero_apply, add_zero]
    refine norm_cfill_le ?_
    rwa [Complex.ofReal_im, abs_zero]
  have key : ∀ᶠ β in 𝓝 0, H β - D.cincr (c * ∑ i, β i) = Q β * (L β - D.cbsol (c * ∑ i, β i)) := by
    filter_upwards [hH, hdom, hQe] with β h1 h2 h3
    ext ω
    rw [sub_apply, h1 ω, D.cincr_eq h2, sub_sub_sub_cancel_right, h3 ω]
    rfl
  have hS : Null n fun β : Fin n → ℂ => (0 : Ω →ᵇ ℂ) + ∑ i, (e i (β i) - β i • e') := by
    refine Null.single (e := fun i s => e i s - s • e') (fun i => ?_) (by simp [he0])
    have h := (he i).sub ((hasDerivAt_id (0:ℂ)).smul_const e')
    rwa [one_smul, sub_self] at h
  have heq : (fun β => L β - D.cbsol (c * ∑ i, β i)) =ᶠ[𝓝 0] fun β => K (Q β * (L β - D.cbsol (c * ∑ i, β i))) +
      ((0 : Ω →ᵇ ℂ) + ∑ i, (e i (β i) - β i • e')) := by
    filter_upwards [hLH, key] with β h1 h2
    rw [← h2, map_sub, zero_add, Finset.sum_sub_distrib]
    ext ω
    have h3 : (∑ i, β i • e') ω = c * (∑ i, β i) * D.σ ω := by
      rw [← Finset.sum_smul, smul_apply, he', smul_eq_mul]; ring
    have h4 := D.cbsol_eq (c * ∑ i, β i) ω
    rw [← hK] at h4
    simp only [sub_apply, add_apply]
    rw [h3, h4]
    conv_lhs => rw [h1]
    rw [add_apply]
    ring
  have hN := Null.core K (fun v => D.eq_zero_of_linear hK hQ1 v) ((Reg.of_differentiable hL).sub (Reg.of_differentiable hW))
    (Reg.of_differentiable hQ) rfl hS heq
  exact ⟨hN, (Null.mul_left (Reg.of_differentiable hQ) hN).congr (key.mono fun β h => h.symm)⟩

/-- The same with one function e for all variables. -/
theorem null_sub {K : (Ω →ᵇ ℂ) →L[ℂ] Ω →ᵇ ℂ} (hK : ∀ f ω, K f ω = ∫ y, f y ∂D.κ ω) {n : ℕ} {L H : (Fin n → ℂ) → Ω →ᵇ ℂ}
    {e : ℂ → Ω →ᵇ ℂ} {e' : Ω →ᵇ ℂ} {c : ℂ} (hL : ∀ᶠ β in 𝓝 0, DifferentiableAt ℂ L β) (hL0 : L 0 = 0)
    (hH : ∀ᶠ β in 𝓝 0, ∀ ω, H β ω = csoft (D.l0 ω + L β ω) - csoft (D.l0 ω))
    (hLH : ∀ᶠ β in 𝓝 0, L β = K (H β) + ∑ i, e (β i)) (he0 : e 0 = 0) (he : HasDerivAt e e' 0) (he' : ∀ ω, e' ω = c * D.σ ω) :
    Null n (fun β => L β - D.cbsol (c * ∑ i, β i)) ∧ Null n (fun β => H β - D.cincr (c * ∑ i, β i)) :=
  D.null_sub_pairs hK hL hL0 hH hLH (fun _ => he0) (fun _ => he) he'

end Table

#print axioms Taylor.factor
#print axioms Table.eq_zero_of_linear
#print axioms Table.null_sub_pairs
#print axioms Table.null_sub
end XXZ.AnnalsGibbs.TBA
end
