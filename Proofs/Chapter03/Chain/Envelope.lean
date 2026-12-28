import FourierLimit

/-! The length of a subinterval need not select the same saddle as
the length of the whole chain. Taking absolute values removes its
linear phase, with the field still free in a neighbourhood. -/
noncomputable section
open Filter Real
open scoped Topology
namespace XXZ.AnnalsGibbs.Original
open Gibbs Gibbs.Bond Product
set_option maxHeartbeats 1250000
variable {b Δ z : ℝ} {p A : ℂ → ℂ}

theorem centred_mod (b Δ x θ : ℝ) (n m : ℕ) {d : ℝ} (hd : deriv p x = (d:ℂ)) :
    ‖centred b Δ x n m θ‖ =
      ‖prefactor b Δ p n ((x:ℂ)+θ*Complex.I)‖ / ‖prefactor b Δ p n x‖ *
      ‖Complex.exp ((n:ℂ) * fourierIncrement p x θ)‖ := by
  have he : (n:ℂ)*fourierIncrement p x θ =
      (n:ℂ)*p ((x:ℂ)+θ*Complex.I) - n*p x - (↑((n:ℝ)*θ*d):ℂ)*Complex.I := by
    rw [fourierIncrement,hd,mul_comm Complex.I]
    push_cast
    ring
  rw [centred_norm _ _ _ _ _ _ (Complex.exp_ne_zero (n * p x)),prefactor,prefactor,
    he, Complex.exp_sub,Complex.exp_sub]
  simp only [norm_div,Complex.norm_exp_ofReal_mul_I,div_one]
  have ht := norm_ne_zero_iff.mpr (Complex.exp_ne_zero ((n:ℂ)*p ((x:ℂ)+θ*Complex.I)))
  have hx := norm_ne_zero_iff.mpr (Complex.exp_ne_zero ((n:ℂ)*p x))
  have hz : ‖complexFreeZ b Δ n x‖ ≠ 0 := by
    rw [complexFreeZ_real]
    exact norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr (partition_pos (free_self _ _ _ _)).ne')
  field_simp

theorem Expansion.gaussian (h : Expansion b Δ z p A) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N : ℕ, ∀ᶠ x : ℝ in 𝓝 z, ∀ n : ℕ, N ≤ n →
      ∀ m : ℕ, ∀ θ : ℝ, |θ| ≤ π →
      ‖centred b Δ x n m θ‖ ≤ C * exp (-c * n * θ^2) := by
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
  let a := ‖A z‖/4
  have ha : 0 < a := div_pos (norm_pos_iff.mpr h.ne) (by norm_num)
  obtain ⟨D,q,_,hq,he⟩ := h.est
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((Gibbs.Centered.exp_decay D hq).eventually
    (gt_mem_nhds ha))
  have hv' : 2*a < ‖A z‖ := by unfold a; linarith [norm_pos_iff.mpr h.ne]
  have hl := (Complex.continuous_ofReal.tendsto z).eventually
    (he.and (h.amp.continuousAt.norm.eventually (lt_mem_nhds hv')))
  let c := min (v/4) (γ/π^2)
  refine ⟨max R K / a,c,by positivity,by unfold c; positivity,N+1,?_⟩
  filter_upwards [hfar,hl,Metric.ball_mem_nhds z hδ,h.real_eq,deriv_extension h.reg h.real_eq]
    with x hf hx hx' hp hd n hn m θ hθ'
  have hn' : 0 < n := by omega
  have hne : a ≤ ‖prefactor b Δ p n x‖ := by
    have h1 := (hx.1 n hn').trans (le_of_lt (hN n (by omega)))
    have h2 : 2*a < ‖A x‖ := hx.2
    rw [norm_sub_rev] at h1
    linarith only [h1,h2,norm_le_norm_sub_add (A x) (prefactor b Δ p n x)]
  rcases le_total |θ| δ with hθ | hθ
  · have hdist : |x - z| < δ := by simpa [Real.dist_eq] using hx'
    have hw : (x:ℂ)+θ*Complex.I ∈ Metric.ball (z:ℂ) η := by
      rw [Metric.mem_ball,dist_eq_norm,add_sub_right_comm]
      refine (norm_add_le _ _).trans_lt ?_
      rw [← Complex.ofReal_sub,Complex.norm_real,norm_mul,Complex.norm_I,mul_one,
        Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
      linarith
    rw [centred_mod _ _ _ _ _ _ hd]
    refine mul_le_mul (div_le_div₀ (by positivity) ((hs hw n hn').trans (le_max_left R K))
      ha hne) ((ht _ _ (hdist.le.trans hδε) (hθ.trans hδε) n).trans ?_)
      (norm_nonneg _) (by positivity)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg _)) (sq_nonneg _))
  · rw [centred_norm _ _ _ _ _ _ (Complex.exp_ne_zero (n * (pressure b Δ x : ℂ)))]
    rw [prefactor,hp] at hne
    rw [div_mul_eq_mul_div]
    refine div_le_div₀ (by positivity) ((hf θ hθ hθ' n hn').trans ?_) ha hne
    refine mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (by positivity)
    have hc : 0 < c := by unfold c; positivity
    have hs : c * θ^2 ≤ γ := by
      have hsq : θ^2 ≤ π^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg θ) hθ' _
      exact (mul_le_mul_of_nonneg_left hsq hc.le).trans
        ((le_div_iff₀ (by positivity : 0 < π^2)).mp (min_le_right _ _))
    nlinarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end XXZ.AnnalsGibbs.Original
