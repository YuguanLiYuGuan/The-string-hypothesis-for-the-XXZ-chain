import ProofUniformFar
import ProofUniformTaylor
import ProofUniformGauss

/-! Uniform local limit along arbitrary diverging chain lengths.
Based on Prefactor.lean and FourierLimit.lean, now with varying couplings. -/
noncomputable section
open Filter Metric Real
open scoped Topology
namespace XXZ.AnnalsGibbs.Original.Uniform
open Gibbs Gibbs.Bond
set_option maxHeartbeats 1100000

variable {q : Pair} {z : ℝ} {p A : Pair → ℂ → ℂ} {Q : ℕ → Pair} {Z : ℕ → ℝ}
  {L M : ℕ → ℕ}

theorem Family.limit (h : Family q z p A) (hQ : Tendsto Q atTop (𝓝 q))
    (hL : Tendsto L atTop atTop) {w : ℕ → ℂ} (hw : Tendsto w atTop (𝓝 (z:ℂ))) :
    Tendsto (fun n => prefactor (Q n).2 (Q n).1 (p (Q n)) (L n) (w n))
      atTop (𝓝 (A q z)) := by
  obtain ⟨C,γ,_,hγ,he⟩ := h.est
  have ht : Tendsto (fun n : ℕ => C * Real.exp (-γ*n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (neg_lt_zero.mpr hγ))).const_mul C
  have ht' : Tendsto (fun n => prefactor (Q n).2 (Q n).1 (p (Q n)) (L n) (w n) -
      A (Q n) (w n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ht.comp hL)
      (.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [(hQ.prodMk_nhds hw).eventually he,hL.eventually (eventually_gt_atTop 0)]
      with n hn hn'
    exact hn (L n) hn'
  have htA : Tendsto (fun n => A (Q n) (w n)) atTop (𝓝 (A q z)) :=
    h.amp.tendsto.comp (hQ.prodMk_nhds hw)
  simpa using ht'.add htA

theorem Family.upper (h : Family q z p A) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ x : Pair × ℂ in 𝓝 (q,(z:ℂ)), ∀ n : ℕ, 0 < n →
      ‖prefactor x.1.2 x.1.1 (p x.1) n x.2‖ ≤ R := by
  obtain ⟨C,γ,hC,hγ,he⟩ := h.est
  refine ⟨C + (‖A q z‖ + 1),by positivity,?_⟩
  filter_upwards [he,h.amp.norm.eventually (gt_mem_nhds (lt_add_one _))]
    with w hw ha n hn
  refine (norm_le_norm_sub_add _ (A w.1 w.2)).trans (add_le_add ((hw n hn).trans ?_) (le_of_lt ha))
  exact mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) (Nat.cast_nonneg _)))

theorem Family.small (h : Family q z p A) (hQ : Tendsto Q atTop (𝓝 q))
    (hZ : Tendsto Z atTop (𝓝 z)) (hL : Tendsto L atTop atTop)
    (hd : ∀ᶠ n in atTop, HasDerivAt (pressure (Q n).2 (Q n).1)
      ((M n:ℝ)/L n - 1/2) (Z n)) (t : ℝ) :
    Tendsto (fun n => centred (Q n).2 (Q n).1 (Z n) (L n) (M n) (t / √(L n:ℝ))) atTop
      (𝓝 (exp (-varianceAt q z * t^2 / 2) : ℂ)) := by
  have hx : Tendsto (fun n => (Z n : ℂ)) atTop (𝓝 (z:ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hZ
  have ht : Tendsto (fun n : ℕ => t / √(L n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hL))
  have hw : Tendsto (fun n : ℕ => (Z n:ℂ) + (↑(t / √(L n:ℝ)):ℂ)*Complex.I) atTop (𝓝 (z:ℂ)) := by
    simpa [Function.comp_def] using hx.add
      (((Complex.continuous_ofReal.tendsto _).comp ht).mul_const Complex.I)
  have he := (Complex.continuous_exp.tendsto _).comp (h.exponent_limit hQ hZ hL t)
  have hl := ((h.limit hQ hL hw).div (h.limit hQ hL hx) h.ne).mul he
  rw [div_self h.ne,one_mul,← Complex.ofReal_exp] at hl
  apply hl.congr'
  filter_upwards [(hQ.prodMk_nhds hZ).eventually h.extensions,hd,
    hL.eventually (eventually_gt_atTop 0)] with n hn hd' hn'
  have hdr : deriv (p (Q n)) (Z n : ℂ) = (((M n:ℝ)/L n - 1/2 : ℝ) : ℂ) :=
    hn.1.trans (congrArg Complex.ofReal hd'.deriv)
  exact (centred_near _ _ _ _ hn' hdr).symm

theorem Family.arcs (h : Family q z p A) (hQ : Tendsto Q atTop (𝓝 q))
    (hZ : Tendsto Z atTop (𝓝 z)) (hL : Tendsto L atTop atTop)
    (hd : ∀ᶠ n in atTop, HasDerivAt (pressure (Q n).2 (Q n).1)
      ((M n:ℝ)/L n - 1/2) (Z n)) :
    ∃ δ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ᶠ n in atTop, ∀ θ : ℝ, |θ| ≤ δ →
        ‖centred (Q n).2 (Q n).1 (Z n) (L n) (M n) θ‖ ≤ C * exp (-c * L n * θ^2)) ∧
      (∀ᶠ n in atTop, ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ π →
        ‖centred (Q n).2 (Q n).1 (Z n) (L n) (M n) θ‖ ≤ C * exp (-c * L n)) := by
  let v := varianceAt q z
  have hv : 0 < v := pressure_curvature _ _ _
  obtain ⟨ε,hε,ht⟩ := h.central hQ hZ hv
  obtain ⟨R,hR,hup⟩ := h.upper
  obtain ⟨η,hη,hs⟩ := Metric.mem_nhds_iff.mp hup
  let δ := min (min ε (η/3)) (π/2)
  have hδ : 0 < δ := by unfold δ; positivity
  have hπ : δ < π := (min_le_right _ _).trans_lt (half_lt_self pi_pos)
  have hδε : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hδη : δ ≤ η/3 := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨K,γ,hK,hγ,hfar⟩ := Propagation.far_all q.2 q.1 z hδ hπ
  let a := ‖A q z‖/2
  have ha : 0 < a := half_pos (norm_pos_iff.mpr h.ne)
  have hx : Tendsto (fun n => (Z n : ℂ)) atTop (𝓝 (z:ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hZ
  have hlow : ∀ᶠ n in atTop, a ≤ ‖prefactor (Q n).2 (Q n).1 (p (Q n)) (L n) (Z n)‖ :=
    (h.limit hQ hL hx).norm.eventually (le_mem_nhds (half_lt_self (norm_pos_iff.mpr h.ne)))
  have hpair := hQ.prodMk_nhds hZ
  have hfar' : Tendsto (fun n => ((Q n).1,(Q n).2,Z n)) atTop (𝓝 (q.1,q.2,z)) :=
    ((continuous_fst.tendsto q).comp hQ).prodMk_nhds (((continuous_snd.tendsto q).comp hQ).prodMk_nhds hZ)
  refine ⟨δ,max R K / a,min (v/4) γ,by positivity,by positivity,?_,?_⟩
  · filter_upwards [hpair.eventually h.extensions,hd,ht,hlow,hL.eventually (eventually_gt_atTop 0),
      (hQ.prodMk_nhds hx).eventually (ball_mem_nhds _ hδ)] with n hd₀ hd₁ ht' hne hn' hx' θ hθ
    have hdr : deriv (p (Q n)) (Z n : ℂ) = (((M n:ℝ)/L n - 1/2 : ℝ) : ℂ) :=
      hd₀.1.trans (congrArg Complex.ofReal hd₁.deriv)
    have hw : (Q n,(Z n:ℂ)+θ*Complex.I) ∈ ball (q,(z:ℂ)) η := by
      rw [mem_ball]
      rw [Prod.dist_eq,max_lt_iff] at hx' ⊢
      refine ⟨by linarith [hx'.1],?_⟩
      apply lt_of_le_of_lt (dist_triangle _ (Z n:ℂ) _)
      rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_I,mul_one,
        Complex.norm_real,Real.norm_eq_abs]
      linarith [hx'.2]
    rw [centred_near _ _ _ _ hn' hdr,norm_mul,norm_div]
    refine mul_le_mul (div_le_div₀ (by positivity) ((hs hw (L n) hn').trans (le_max_left R K))
      ha hne) ((ht' θ (hθ.trans hδε) (L n)).trans ?_) (norm_nonneg _) (by positivity)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg _)) (sq_nonneg _))
  · filter_upwards [hfar'.eventually hfar,hlow,hL.eventually (eventually_gt_atTop 0),
      hpair.eventually h.real_eq] with n hf hne hn' hp θ hθ hθ'
    have hr : p (Q n) (Z n:ℂ) = (pressure (Q n).2 (Q n).1 (Z n) : ℂ) := hp
    rw [centred_norm _ _ _ _ _ _
      (Complex.exp_ne_zero ((L n:ℂ) * (pressure (Q n).2 (Q n).1 (Z n) : ℂ)))]
    rw [prefactor,hr] at hne
    rw [div_mul_eq_mul_div]
    refine div_le_div₀ (by positivity) ((hf θ hθ hθ' (L n) hn').trans ?_) ha hne
    exact mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg _))) (Real.exp_pos _).le (by positivity)

#print axioms Family.small
#print axioms Family.arcs
end XXZ.AnnalsGibbs.Original.Uniform
end
