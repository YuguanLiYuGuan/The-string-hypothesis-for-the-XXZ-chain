import LocalPressure
import Invert
import GaussTaylor
import FarArc

/-! Uniform bounds for the prefactor and the centred Fourier transform. -/
noncomputable section
open Filter MeasureTheory Real
open scoped Topology
namespace XXZ.AnnalsGibbs.Original
open Gibbs Gibbs.Bond Product
set_option maxHeartbeats 800000
variable {b Δ z : ℝ} {p A : ℂ → ℂ}

theorem Expansion.limit (h : Expansion b Δ z p A) {w : ℕ → ℂ}
    (hw : Tendsto w atTop (𝓝 (z : ℂ))) :
    Tendsto (fun n => prefactor b Δ p n (w n)) atTop (𝓝 (A z)) := by
  obtain ⟨C,γ,_,hγ,he⟩ := h.est
  have ht : Tendsto (fun n : ℕ => C * Real.exp (-γ*n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (neg_lt_zero.mpr hγ))).const_mul C
  have ht' : Tendsto (fun n => prefactor b Δ p n (w n) - A (w n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [hw.eventually he,eventually_gt_atTop 0] with n hn hn'
    exact hn n hn'
  simpa [Function.comp_def] using ht'.add (h.amp.continuousAt.tendsto.comp hw)

theorem Expansion.amplitude_pos (h : Expansion b Δ z p A) :
    ∃ a : ℝ, 0 < a ∧ A z = (a : ℂ) := by
  have ht := h.limit (w := fun _ => (z : ℂ)) tendsto_const_nhds
  let v (n : ℕ) := partition (freeExponent b z Δ n) / Real.exp (n * pressure b Δ z)
  have hv : Tendsto (fun n => (v n : ℂ)) atTop (𝓝 (A z)) := by
    simpa [prefactor,complexFreeZ_real, h.real_eq.self_of_nhds,v] using ht
  have hr : Tendsto v atTop (𝓝 (A z).re) := (Complex.continuous_re.tendsto _).comp hv
  have he := tendsto_nhds_unique hv ((Complex.continuous_ofReal.tendsto _).comp hr)
  refine ⟨(A z).re,?_,he⟩
  have hn := ge_of_tendsto' hr (fun n =>
    (div_pos (partition_pos (free_self b z Δ n)) (Real.exp_pos _)).le)
  exact hn.lt_of_ne fun hh => h.ne (by rw [he,← hh,Complex.ofReal_zero])

theorem Expansion.upper (h : Expansion b Δ z p A) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ w in 𝓝 (z : ℂ), ∀ n : ℕ, 0 < n →
      ‖prefactor b Δ p n w‖ ≤ R := by
  obtain ⟨C,γ,hC,hγ,he⟩ := h.est
  refine ⟨C + (‖A z‖ + 1),by positivity,?_⟩
  filter_upwards [he,h.amp.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))]
    with w hw ha n hn
  refine (norm_le_norm_sub_add _ (A w)).trans (add_le_add ((hw n hn).trans ?_) (le_of_lt ha))
  exact mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) (Nat.cast_nonneg _)))

def centred (b Δ x : ℝ) (n m : ℕ) (θ : ℝ) : ℂ :=
  Complex.exp (-((θ : ℂ) * Complex.I * ((m : ℂ) - n/2))) *
    (tiltZ b Δ x θ n / (partition (freeExponent b x Δ n) : ℂ))

theorem centred_measurable (b Δ x : ℝ) (n m : ℕ) : Measurable (centred b Δ x n m) := by
  apply Continuous.measurable
  unfold centred tiltZ
  fun_prop

theorem centred_integral (b Δ x : ℝ) (n m : ℕ) :
    (mass m (freeExponent b x Δ n) : ℂ) =
    (1 / (2*π)) * ∫ θ in Set.Icc (-π) π, centred b Δ x n m θ := by
  rw [tiltZ_inversion_normalized,intervalIntegral.integral_of_le (by linarith [pi_pos]),
    integral_Icc_eq_integral_Ioc,one_div,div_eq_inv_mul]
  rfl

theorem centred_near (b Δ x θ : ℝ) {n m : ℕ} (hn : 0 < n)
    (hd : deriv p x = (((m:ℝ) / n - 1/2 : ℝ) : ℂ)) :
    centred b Δ x n m θ =
      prefactor b Δ p n ((x : ℂ)+θ*Complex.I) / prefactor b Δ p n x *
        Complex.exp ((n:ℂ) * fourierIncrement p x θ) := by
  have h : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : (n:ℂ)*fourierIncrement p x θ =
      (n:ℂ)*p ((x:ℂ)+θ*Complex.I) - n*p x - θ*Complex.I*((m:ℂ)-n/2) := by
    rw [fourierIncrement,hd,mul_comm Complex.I]
    push_cast
    field_simp
  rw [centred, prefactor, prefactor, tiltZ_complex,complexFreeZ_real, he,
    Complex.exp_sub,Complex.exp_sub,Complex.exp_neg]
  have hz := Complex.exp_ne_zero ((n:ℂ)*p ((x:ℂ)+θ*Complex.I))
  have hx := Complex.exp_ne_zero ((n:ℂ)*p x)
  have ht := Complex.exp_ne_zero (θ*Complex.I*((m:ℂ)-n/2))
  have hm := Complex.ofReal_ne_zero.mpr (partition_pos (free_self b x Δ n)).ne'
  field_simp

end XXZ.AnnalsGibbs.Original
