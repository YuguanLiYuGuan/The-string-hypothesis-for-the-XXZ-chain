import PhysicalConclusion

/-! Uniform zero-free neighbourhood and control of the denominator for
the insertion of a local observable. The growth exponent may be arbitrarily
small, with a common neighbourhood for all support sizes. -/
noncomputable section
open Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Original
open Gibbs Gibbs.Bond Product
set_option maxHeartbeats 1100000

def realPair (v : Params) : Params := (v.1.re, v.2.re)

theorem pair_amplitude_window (b Δ z : ℝ) :
    ∃ (p : Params → ℂ) (a : ℝ) (N : ℕ), ContinuousAt p (b,z) ∧ 0 < a ∧
      ∀ᶠ v in 𝓝 ((b:ℂ),(z:ℂ)), ∀ n : ℕ, N ≤ n →
        a * Real.exp (n * (p v).re) ≤ ‖matrixPairZ Δ n v‖ ∧
        ‖matrixPairZ Δ n v‖ ≤ 3 * a * Real.exp (n * (p v).re) := by
  obtain ⟨p,A,hp,hA,hr,C,γ,_,hg,h⟩ := gibbs_joint_expansion b Δ z
  obtain ⟨a,ha,ha'⟩ := hr.self_of_nhds.2
  change A (b,z) = (a:ℂ) at ha'
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-γ)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hg))).const_mul C
  rw [mul_zero] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (by positivity : 0 < a/4)))
  refine ⟨p,a/2,N+1,hp.continuousAt,by positivity,?_⟩
  filter_upwards [h, hA.continuousAt.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < a/4))]
    with v hv hva n hn
  rw [dist_eq_norm] at hva
  have h1 := hv n (by omega)
  have h2 := hN n (by omega)
  rw [← Real.exp_nat_mul, mul_comm (n:ℝ)] at h2
  have ht3 := dist_triangle (matrixPairZ Δ n v / Complex.exp (n * p v)) (A v) (A (b,z))
  simp only [dist_eq_norm] at ht3
  have h3 := ht3.trans (add_le_add (h1.trans h2.le) hva.le)
  have h4 := (abs_norm_sub_norm_le _ _).trans h3
  rw [norm_div, Complex.norm_exp, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero, ha', Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, abs_le] at h4
  exact ⟨(le_div_iff₀ (Real.exp_pos _)).mp (by linarith),
    (div_le_iff₀ (Real.exp_pos _)).mp (by linarith)⟩

theorem insertion_denominator (b Δ z : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ v in 𝓝 ((b:ℂ),(z:ℂ)), ∀ n : ℕ, N ≤ n →
      matrixPairZ Δ n v ≠ 0 ∧
      partition (freeExponent v.1.re v.2.re Δ n) ≤
        3 * Real.exp (ε*n) * ‖matrixPairZ Δ n v‖ := by
  obtain ⟨p,a,N,hp,ha,h⟩ := pair_amplitude_window b Δ z
  have ht : Tendsto realPair (𝓝 ((b:ℂ),(z:ℂ))) (𝓝 ((b:ℂ),(z:ℂ))) := by
    have hs : Continuous realPair := by unfold realPair; fun_prop
    simpa [realPair] using hs.tendsto ((b:ℂ),(z:ℂ))
  have hv : Tendsto (fun v => (p (realPair v)).re - (p v).re) (𝓝 ((b:ℂ),(z:ℂ))) (𝓝 0) := by
    have hpr := (Complex.continuous_re.tendsto _).comp hp.tendsto
    simpa [Function.comp_def] using ((hpr.comp ht).sub hpr)
  refine ⟨N,?_⟩
  filter_upwards [h,ht.eventually h,hv.eventually (gt_mem_nhds he)] with v hv hr hw n hn
  have hl := (hv n hn).1
  refine ⟨norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hl),?_⟩
  have hu := (hr n hn).2
  rw [realPair, matrixPairZ_partition, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (partition_pos (free_self ..))] at hu
  refine hu.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity)))
  rw [show 3 * Real.exp (ε*n) * (a * Real.exp (n * (p v).re)) =
    3 * a * (Real.exp (ε*n) * Real.exp (n * (p v).re)) by ring, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  change (n:ℝ) * (p (realPair v)).re ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left hw.le (Nat.cast_nonneg n)]

#print axioms pair_amplitude_window
#print axioms insertion_denominator
end XXZ.AnnalsGibbs.Original
end
