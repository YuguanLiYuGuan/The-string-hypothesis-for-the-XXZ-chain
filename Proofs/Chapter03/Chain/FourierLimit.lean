import Prefactor
import Variance

/-! Uniform bounds on the characteristic function of the physical
free-end chain, at a field allowed to vary with the length. -/
noncomputable section
open Filter Real
open scoped Topology
namespace XXZ.AnnalsGibbs.Original
open Gibbs Gibbs.Bond Product
set_option maxHeartbeats 950000

variable {b Δ z : ℝ} {p A : ℂ → ℂ} {Z : ℕ → ℝ} {M : ℕ → ℕ}

theorem centred_norm (b Δ x θ : ℝ) (n m : ℕ) {u : ℂ} (hu : u ≠ 0) :
    ‖centred b Δ x n m θ‖ =
      ‖complexFreeZ b Δ n ((x:ℂ)+θ*Complex.I) / u‖ /
      ‖complexFreeZ b Δ n x / u‖ := by
  have he : -((θ:ℂ) * Complex.I * ((m:ℂ) - n/2)) =
      ((-θ * ((m:ℝ) - n/2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [centred,he,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,
    tiltZ_complex,complexFreeZ_real,← norm_div, div_div_div_cancel_right₀ hu]

theorem Expansion.centre_deriv (h : Expansion b Δ z p A) (hZ : Tendsto Z atTop (𝓝 z))
    (hd : ∀ᶠ n : ℕ in atTop, HasDerivAt (pressure b Δ) ((M n:ℝ)/n - 1/2) (Z n)) :
    ∀ᶠ n : ℕ in atTop, deriv p (Z n) = (((M n:ℝ)/n - 1/2 : ℝ) : ℂ) := by
  filter_upwards [hZ.eventually (deriv_extension h.reg h.real_eq),hd] with n hn hn'
  rw [hn,hn'.deriv]

theorem Expansion.small_frequency (h : Expansion b Δ z p A) (hZ : Tendsto Z atTop (𝓝 z))
    (hd : ∀ᶠ n : ℕ in atTop, HasDerivAt (pressure b Δ) ((M n:ℝ)/n - 1/2) (Z n)) (t : ℝ) :
    Tendsto (fun n : ℕ => centred b Δ (Z n) n (M n) (t / √(n:ℝ))) atTop
      (𝓝 (exp (-deriv (deriv (pressure b Δ)) z * t^2 / 2) : ℂ)) := by
  have hx : Tendsto (fun n => (Z n : ℂ)) atTop (𝓝 (z:ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hZ
  have ht : Tendsto (fun n : ℕ => t / √(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hw : Tendsto (fun n : ℕ => (Z n:ℂ) + (↑(t / √(n:ℝ)):ℂ)*Complex.I) atTop (𝓝 (z:ℂ)) := by
    simpa [Function.comp_def] using hx.add
      (((Complex.continuous_ofReal.tendsto _).comp ht).mul_const Complex.I)
  have hl := ((h.limit hw).div (h.limit hx) h.ne).mul
    (fourier_taylor_limit h.reg h.curvature_eq hZ t)
  rw [div_self h.ne,one_mul] at hl
  apply hl.congr'
  filter_upwards [h.centre_deriv hZ hd,eventually_gt_atTop 0] with n hn hn'
  exact (centred_near _ _ _ _ hn' hn).symm

theorem Expansion.arc_bounds (h : Expansion b Δ z p A) (hZ : Tendsto Z atTop (𝓝 z))
    (hd : ∀ᶠ n : ℕ in atTop, HasDerivAt (pressure b Δ) ((M n:ℝ)/n - 1/2) (Z n)) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
      (∀ᶠ n : ℕ in atTop, ∀ θ : ℝ, |θ| ≤ δ →
        ‖centred b Δ (Z n) n (M n) θ‖ ≤ C * exp (-c * n * θ^2)) ∧
      (∀ᶠ n : ℕ in atTop, ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ π →
        ‖centred b Δ (Z n) n (M n) θ‖ ≤ C * exp (-c * n)) := by
  let v := deriv (deriv (pressure b Δ)) z
  have hv : 0 < v := pressure_curvature b Δ z
  obtain ⟨ε,hε,ht⟩ := fourier_taylor_bound h.reg h.curvature_eq hv
  obtain ⟨R,hR,hup⟩ := h.upper
  obtain ⟨η,hη,hs⟩ := Metric.mem_nhds_iff.mp hup
  let δ := min (min ε (η/3)) (π/2)
  have hδ : 0 < δ := by unfold δ; positivity
  have hπ : δ < π := (min_le_right _ _).trans_lt (half_lt_self pi_pos)
  have hδε : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hδη : δ ≤ η/3 := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨K,γ,hK,hγ,hfar⟩ := far_arc b Δ z hδ hπ
  let a := ‖A z‖/2
  have ha : 0 < a := half_pos (norm_pos_iff.mpr h.ne)
  have hx : Tendsto (fun n => (Z n : ℂ)) atTop (𝓝 (z:ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hZ
  have hlow : ∀ᶠ n : ℕ in atTop, a ≤ ‖prefactor b Δ p n (Z n)‖ :=
    (h.limit hx).norm.eventually (le_mem_nhds (half_lt_self (norm_pos_iff.mpr h.ne)))
  refine ⟨δ,max R K / a,min (v/4) γ,hδ,by positivity,by positivity,?_,?_⟩
  · filter_upwards [h.centre_deriv hZ hd,hlow,eventually_gt_atTop 0,
      hZ.eventually (Metric.ball_mem_nhds z hδ)] with n hn hne hn' hx' θ hθ
    have hdist : |Z n - z| < δ := by simpa [Real.dist_eq] using hx'
    have hw : (Z n:ℂ)+θ*Complex.I ∈ Metric.ball (z:ℂ) η := by
      rw [Metric.mem_ball,dist_eq_norm,add_sub_right_comm]
      refine (norm_add_le _ _).trans_lt ?_
      rw [← Complex.ofReal_sub,Complex.norm_real,norm_mul,Complex.norm_I,mul_one,
        Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
      linarith
    rw [centred_near _ _ _ _ hn' hn,norm_mul,norm_div]
    refine mul_le_mul (div_le_div₀ (by positivity) ((hs hw n hn').trans (le_max_left R K))
      ha hne) ((ht _ _ (hdist.le.trans hδε) (hθ.trans hδε) n).trans ?_)
      (norm_nonneg _) (by positivity)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg _)) (sq_nonneg _))
  · filter_upwards [hZ.eventually hfar,hlow,eventually_gt_atTop 0,
      hZ.eventually h.real_eq] with n hf hne hn' hp θ hθ hθ'
    rw [centred_norm _ _ _ _ _ _ (Complex.exp_ne_zero (n * (pressure b Δ (Z n) : ℂ)))]
    rw [prefactor,hp] at hne
    rw [div_mul_eq_mul_div]
    refine div_le_div₀ (by positivity) ((hf θ hθ hθ' n hn').trans ?_) ha hne
    exact mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg _))) (Real.exp_pos _).le (by positivity)

theorem free_local_limit (b Δ : ℝ) {z : ℝ} {Z : ℕ → ℝ} {M : ℕ → ℕ}
    (hZ : Tendsto Z atTop (𝓝 z))
    (hd : ∀ᶠ n : ℕ in atTop, HasDerivAt (pressure b Δ) ((M n:ℝ)/n - 1/2) (Z n)) :
    Tendsto (fun n : ℕ => √(n:ℝ) * mass (M n) (freeExponent b (Z n) Δ n)) atTop
      (𝓝 (1 / √(2 * π * deriv (deriv (pressure b Δ)) z))) := by
  obtain ⟨p,A,h⟩ := complex_expansion b Δ z
  obtain ⟨δ,C,c,_,hC,hc,hn,hf⟩ := h.arc_bounds hZ hd
  have hl := fourier_gaussian_limit (F := fun n => centred b Δ (Z n) n (M n))
    hC.le hc (pressure_curvature b Δ z) (fun _ => centred_measurable _ _ _ _ _) hn hf
      (h.small_frequency hZ hd)
  have he (n : ℕ) :
      ((√(n:ℝ) * mass (M n) (freeExponent b (Z n) Δ n) : ℝ) : ℂ) =
        (√(n:ℝ):ℂ) * (1 / (2 * π)) *
          ∫ θ in Set.Icc (-π) π, centred b Δ (Z n) n (M n) θ := by
    rw [Complex.ofReal_mul,centred_integral,mul_assoc]
  simp_rw [← he] at hl
  rw [← Complex.ofReal_one,← Complex.ofReal_div] at hl
  exact (Complex.continuous_re.tendsto _).comp hl

end XXZ.AnnalsGibbs.Original
