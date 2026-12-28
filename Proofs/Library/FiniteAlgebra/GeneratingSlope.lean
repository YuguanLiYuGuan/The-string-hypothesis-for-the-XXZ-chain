import XXZ.PhaseThreeGenerating
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Step 61 arithmetic, §2. Choose a positive and a negative exponential
parameter. For the exponential tail estimate only the first term of
log(1 ± f(x)²) is needed, with f = sinh and f = sin respectively. -/

noncomputable section
open Finset Filter Real
open scoped Topology
namespace XXZ.PhaseThreeCount

private theorem log_tangent {f : ℝ → ℝ} {d c : ℝ} (hc : c ≠ 0) (hd : d ≠ 0)
    (hf : HasDerivAt f d 0) (h0 : f 0 = 0) :
    Tendsto (fun x : ℝ => log (1+c*f x^2) / x^2) (𝓝[>] 0) (𝓝 (c*d^2)) := by
  have h : Tendsto (fun x : ℝ => f x / x) (𝓝[>] 0) (𝓝 d) := by
    simpa only [zero_add,h0,sub_zero,smul_eq_mul,← div_eq_inv_mul] using hf.tendsto_slope_zero_right
  have hg : Tendsto (fun x : ℝ => c*f x^2) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa only [h0,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using
        ((hf.continuousAt.tendsto.pow 2).const_mul c).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0))
    filter_upwards [h.eventually_ne hd] with x hx
    exact mul_ne_zero hc (pow_ne_zero _ (left_ne_zero_of_mul (by
      rw [← div_eq_mul_inv]
      exact hx : f x * x⁻¹ ≠ 0)))
  have hlog : Tendsto (fun u : ℝ => log (1+u)/u) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [log_one,sub_zero,smul_eq_mul,← div_eq_inv_mul,inv_one] using
      (hasDerivAt_log (one_ne_zero : (1:ℝ) ≠ 0)).tendsto_slope_zero
  have he := (hlog.comp hg).mul ((h.pow 2).const_mul c)
  rw [one_mul] at he
  refine he.congr' ?_
  filter_upwards [hg.eventually (self_mem_nhdsWithin)] with x hx
  change c * f x^2 ≠ 0 at hx
  change log (1+c*f x^2)/(c*f x^2) * (c*(f x/x)^2) = _
  rw [div_pow,← mul_div_assoc,← mul_div_assoc,div_mul_cancel₀ _ hx]

variable {s : ℕ}

private theorem choose_tilt (hs : 0 < s) {c ε : ℝ} (he : 0 < ε) (hc : c^2 = 1)
    (f : ℝ → ℝ) (hf : HasDerivAt f 1 0) (hf0 : f 0 = 0) :
    ∃ x : ℝ, 0 < x ∧ 2*x ≤ π ∧ 0 < 1+c*f x^2 ∧ 0 < 1+c*f (x/s)^2 ∧
      0 < c*log (1+c*f x^2) ∧
      log (1+c*f (x/s)^2) < (1/(s:ℝ)^2 + c*ε)*log (1+c*f x^2) := by
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc
  have hs0 : (s:ℝ) ≠ 0 := by positivity
  have h1 := log_tangent hc0 one_ne_zero hf hf0
  have hfd : HasDerivAt (fun x : ℝ => f (x/s)) (1/s) 0 := by
    have hi : HasDerivAt (fun x : ℝ => x/s) (1/s) 0 :=
      (hasDerivAt_id' (0:ℝ)).div_const (s:ℝ)
    have h := hf.comp_of_eq 0 hi (zero_div _).symm
    rw [one_mul] at h
    exact h
  have h2 := log_tangent hc0 (one_div_ne_zero hs0) hfd (by simp [hf0])
  have h3 := (h1.const_mul (1/(s:ℝ)^2 + c*ε)).sub h2
  have hp : 0 < (1/(s:ℝ)^2 + c*ε)*(c*1^2) - c*(1/(s:ℝ))^2 := by
    rw [div_pow]
    nlinarith [congrArg (fun r => r*ε) hc]
  have h4 := (h1.const_mul c).eventually (lt_mem_nhds
    (show 0 < c*(c*1^2) by nlinarith))
  have pos {g : ℝ → ℝ} (hg : ContinuousAt g 0) (hg0 : g 0 = 0) :
      ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < 1+c*g x^2 :=
    ((continuousAt_const.add (continuousAt_const.mul (hg.pow 2))).eventually
      (lt_mem_nhds (show 0 < (1:ℝ)+c*g 0^2 by simp [hg0]))).filter_mono nhdsWithin_le_nhds
  have hbnd : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x ∧ x < π/2 :=
    (eventually_mem_nhdsWithin).and
      ((eventually_lt_nhds (half_pos Real.pi_pos)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨x,⟨hx,hπ⟩,ha,hb,ht,hg⟩ :=
    (hbnd.and ((pos hf.continuousAt hf0).and ((pos hfd.continuousAt (by simp [hf0])).and
      (h4.and (h3.eventually (lt_mem_nhds hp)))))).exists
  refine ⟨x,hx,by linarith,ha,hb,?_,?_⟩
  · rw [← mul_div_assoc] at ht
    exact (div_pos_iff_of_pos_right (by positivity)).mp ht
  rw [← mul_div_assoc,← sub_div] at hg
  exact sub_pos.mp ((div_pos_iff_of_pos_right (by positivity)).mp hg)

theorem generating_tilt (hs : 0 < s) {c ε : ℝ} (he : 0 < ε)
    (hc : c = 1 ∨ c = -1) :
    ∃ τ γ : ℝ, 0 < c*τ ∧ γ < (1/(s:ℝ)^2 + c*ε)*τ ∧
      ∀ n t, Rows n s t → generating n s t (4*exp τ) ≤ (4*exp γ)^n := by
  rcases hc with rfl|rfl
  · obtain ⟨x,hx,hπ,ha,hb,ht,hg⟩ := choose_tilt hs he (show (1:ℝ)^2 = 1 by norm_num)
      sinh (by simpa using hasDerivAt_sinh 0) sinh_zero
    refine ⟨_,_,ht,hg,?_⟩
    intro n t h
    have e (u : ℝ) : 4*(1+1*sinh u^2) = 2+2*cosh (2*u) := by
      rw [cosh_two_mul,cosh_sq]
      ring
    rw [exp_log ha,exp_log hb,e,e,← mul_div_assoc]
    exact h.hyperbolic_le hs _
  obtain ⟨x,hx,hπ,ha,hb,ht,hg⟩ := choose_tilt hs he (show (-1:ℝ)^2 = 1 by norm_num)
    sin (by simpa using hasDerivAt_sin 0) sin_zero
  refine ⟨_,_,ht,hg,?_⟩
  intro n t h
  have e (u : ℝ) : 4*(1+(-1)*sin u^2) = 2+2*cos (2*u) := by
    rw [cos_two_mul]
    linear_combination -4 * sin_sq_add_cos_sq u
  rw [exp_log ha,exp_log hb,e,e,← mul_div_assoc]
  exact h.circular_le hs (by positivity) hπ

end XXZ.PhaseThreeCount
