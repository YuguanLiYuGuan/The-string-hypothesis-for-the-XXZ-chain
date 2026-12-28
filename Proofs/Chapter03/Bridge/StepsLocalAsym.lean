import Bridge.CluLink
import Bridge.StepsLocalLimit
import Bridge.Press
import StringsIX.ParamIXLimit
import StringsIX.ThermoReverse
import StringsIX.TrIXLower
import StringsIX.TrIXConvergence
import StringsIX.TrIXSize

/-!
The partition function of the chain with free ends at real parameters, 03_gibbs.tex:83-89:
Z_L^0 = Tr e^{K_0} = e^{Lp(b,z)}(A(b,z) + O(e^{-γL})) with A > 0.

Z_L^0 is `partition (freeExponent b z Δ L)`, p is `Chain.press Δ b z`, and A is `amplitude Δ b z`, the limit of Z_L^0 e^{-Lp}.
The constants γ and C of `free_asymptotics` depend only on a bound for |Δ|, |b| and |z|.  The function A lies between C⁻¹ and C,
it is continuous in (Δ,b,z), and it is even in z.

The text derives the formula from the spectral projection of the transfer operator 𝒯_z, with p = log Λ_z - z/2, and states it in a
complex neighbourhood of each real point.  Here all parameters are real and the transfer operator is not used.  The second
difference of log Z_n^0 in n is zero at b = 0.  Its derivative in b is exponentially small in n (`mixed_deriv` of
StringsIX.TrIXSlope), because the means in the free chain depend exponentially weakly on distant sites (`Clu.bergamaschiChen`).
Hence log Z_{n+1}^0 - log Z_n^0 converges to p, and log Z_n^0 - np converges, both exponentially fast.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open Filter hiding join
open scoped Matrix.Norms.L2Operator Topology

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Step61.Site.Fusion.Spin.Pass Product Gibbs Gibbs.Bond Gibbs.Bond.Energy Gibbs.Centered Gibbs.Centered.Cluster
open StringsIX.TraceLimit StringsIX.Resonance.Model Distinct.ColumnTrace.Charge.Grid.Impurity

/-! ### The second difference of log Z_n^0 -/

/-- The means in the free chain depend exponentially weakly on distant sites, uniformly for |b|, |z|, |Δ| ≤ R. -/
theorem uniform_deletion {R : ℝ} (hR : 0 ≤ R) : ∃ d C : ℝ, 0 < d ∧ 2 ≤ C ∧ ∀ b z Δ : ℝ, |b| ≤ R → |z| ≤ R → |Δ| ≤ R →
    Deletion (freeExponent b z Δ) C (128*d) := by
  have hB : 0 < pairBound R R + 2 * (R + 1) := by have := pairBound_nonneg R R; linarith
  obtain ⟨C, γ, κ, μ, τ, hC, hg, hk, hu, ht, _, hloc⟩ := Clu.bergamaschiChen _ hB
  have hd : 0 < min (μ * Real.log 2) (γ * τ) := lt_min (mul_pos hu (Real.log_pos (by norm_num))) (mul_pos hg ht)
  refine ⟨min (μ * Real.log 2) (γ * τ) / 128, max 2 (κ * (1+C)), by positivity, le_max_left _ _, fun b z Δ h1 h2 h3 => ?_⟩
  rw [mul_div_cancel₀ _ (by norm_num : (128:ℝ) ≠ 0)]
  refine prefix_deletion (hloc _ (StringsIX.Resonance.Model.free_links hB ?_)) (le_max_left _ _) (marginal_decay hC hg hk hu ht)
  have := pairBound_mono h1 h3
  linarith

/-- At b = 0 the sites are independent. -/
theorem freeLog_zero (z Δ : ℝ) (n : ℕ) : freeLog 0 z Δ (n+1) = freeLog 0 z Δ n + freeLog 0 z Δ 1 := by
  have h := difference 0 z Δ (n+1) n
  rw [show Bond.pair 0 Δ 0 (n+1) (n-1) n = 0 from zero_smul _ _, ite_self, sub_eq_zero] at h
  have h1 := split_eq 0 z Δ false n 1
  change _ = cutExponent 0 z Δ (n+1) n at h1
  unfold freeLog
  rw [h, ← h1, split_partition (free_self 0 z Δ n),
    Real.log_mul (partition_pos (free_self 0 z Δ n)).ne' (partition_pos (free_self 0 z Δ 1)).ne']

/-- log Z_{n+2}^0 - 2 log Z_{n+1}^0 + log Z_n^0 is exponentially small in n. -/
theorem second_diff {R : ℝ} (hR : 1 ≤ R) : ∃ d E : ℝ, 0 < d ∧ 0 ≤ E ∧ ∀ b z Δ : ℝ, |b| ≤ R → |z| ≤ R → |Δ| ≤ R → ∀ n : ℕ,
    |diffLog z Δ (n+1) b| ≤ E * Real.exp (-12*d*(n+1)) := by
  obtain ⟨d, C, hd, hC, H⟩ := uniform_deletion (zero_le_one.trans hR)
  have hC0 : 0 ≤ C := by linarith
  refine ⟨d, R * (2 * C * pairBound R R * Real.exp (128*d) / d), hd, by have := pairBound_nonneg R R; positivity,
    fun b z Δ hb hz hΔ n => ?_⟩
  have hA : StringsIX.TraceLimit.amplitude d C Δ ≤ 2 * C * pairBound R R * Real.exp (128*d) / d := by
    have h1 : ‖localBond Δ 1‖ ≤ pairBound R R := (pair_norm 1 Δ 0 2 0 1).trans (pairBound_mono (by rwa [abs_one]) hΔ)
    unfold StringsIX.TraceLimit.amplitude
    gcongr
  have key : ∀ u ∈ Set.Icc (-R) R, ∃ a, HasDerivAt (diffLog z Δ (n+1)) a u ∧
      ‖a‖ ≤ StringsIX.TraceLimit.amplitude d C Δ * Real.exp (-12*d*(n+1)) := fun u hu => by
    obtain ⟨a, h1, h2⟩ := mixed_deriv (H u z Δ (abs_le.2 hu) hz hΔ) n
    exact ⟨a, h1, h2.trans (estimate hd hC Δ n)⟩
  have h0 : diffLog z Δ (n+1) 0 = 0 := by
    unfold diffLog
    rw [freeLog_zero z Δ (n+1+1), freeLog_zero z Δ (n+1)]
    ring
  have h1 := (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le (f := diffLog z Δ (n+1))
    (fun u hu => (key u hu).choose_spec.1.differentiableAt)
    (fun u hu => by rw [(key u hu).choose_spec.1.deriv]; exact (key u hu).choose_spec.2)
    (⟨by linarith, by linarith⟩ : (0:ℝ) ∈ Set.Icc (-R) R) (abs_le.1 hb)
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  refine h1.trans ?_
  have h2 := amplitude_nonneg hd hC Δ
  have h3 := pairBound_nonneg R R
  calc _ ≤ 2 * C * pairBound R R * Real.exp (128*d) / d * Real.exp (-12*d*(n+1)) * R := by gcongr
    _ = _ := by ring

/-- a_n = pn + O(1) with second differences of order θ^n has the form a_n = pn + c + O(θ^n). -/
theorem linear_limit {a : ℕ → ℝ} {p θ E M : ℝ} (h1 : θ < 1) (h2 : ∀ n, |a (n+2) - a (n+1) - (a (n+1) - a n)| ≤ E * θ ^ n)
    (h3 : ∀ n : ℕ, |a n - p * n| ≤ M) : ∃ c, Tendsto (fun n : ℕ => a n - p * n) atTop (𝓝 c) ∧
      ∀ n : ℕ, |a n - p * n - c| ≤ E / (1-θ) * θ ^ n / (1-θ) := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, r = fun n : ℕ => a n - p * n := ⟨_, rfl⟩
  have hM : ∀ n, |r n| ≤ M := fun n => by rw [hr]; exact h3 n
  have s1 : ∀ n, dist (r (n+1) - r n) (r (n+1+1) - r (n+1)) ≤ E * θ ^ n := fun n => by
    rw [dist_comm, Real.dist_eq]
    refine le_of_eq_of_le (congrArg abs ?_) (h2 n)
    rw [hr]; push_cast; ring
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric θ E h1 s1)
  have s2 : Tendsto (fun n : ℕ => (n⁻¹ : ℝ) * ∑ i ∈ range n, (r (i+1) - r i)) atTop (𝓝 0) := by
    have s3 := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (M + M)
    rw [zero_mul] at s3
    refine squeeze_zero_norm (fun n => ?_) s3
    rw [sum_range_sub, norm_mul, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hM n) (hM 0))) (by positivity)
  have hq0 : q = 0 := tendsto_nhds_unique hq.cesaro s2
  subst hq0
  have s4 : ∀ n, dist (r n) (r (n+1)) ≤ E / (1-θ) * θ ^ n := fun n => by
    have s5 := dist_le_of_le_geometric_of_tendsto θ E h1 s1 hq n
    rw [Real.dist_eq, sub_zero] at s5
    rw [dist_comm, Real.dist_eq, div_mul_eq_mul_div]
    exact s5
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric θ _ h1 s4)
  refine ⟨c, hr ▸ hc, fun n => ?_⟩
  have s6 := dist_le_of_le_geometric_of_tendsto θ _ h1 s4 hc n
  rw [Real.dist_eq, hr] at s6
  exact s6

theorem partition_none (d : ℕ) : partition (0 : Physical d) = 2 ^ d := by
  let : NormedAlgebra ℚ (Physical d) := .restrictScalars ℚ ℂ _
  unfold partition
  rw [NormedSpace.exp_zero, Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_cast

/-- log Z_L^0 = Lp + O(1), with a constant that depends only on R. -/
theorem freeLog_linear {R : ℝ} (hR : 0 ≤ R) : ∃ M : ℝ, 0 ≤ M ∧ ∀ b z Δ : ℝ, |b| ≤ R → |z| ≤ R → |Δ| ≤ R → ∀ L : ℕ,
    |freeLog b z Δ L - Chain.press Δ b z * L| ≤ M := by
  have h1 : ∀ b z Δ : ℝ, |b| ≤ R → |z| ≤ R → |Δ| ≤ R → ∀ L : ℕ, 0 < L →
      |freeLog b z Δ L - Chain.press Δ b z * L| ≤ uniformCost (16 * (R + pairBound R R)) := fun b z Δ hb hz hΔ L hL => by
    rw [press_eq]
    refine (pressure_rate b Δ z ?_).2 L hL
    unfold Bond.size
    linarith [pairBound_mono hb hΔ]
  have h0 : 0 ≤ uniformCost (16 * (R + pairBound R R)) :=
    (abs_nonneg _).trans (h1 0 0 0 (by rwa [abs_zero]) (by rwa [abs_zero]) (by rwa [abs_zero]) 1 one_pos)
  refine ⟨_, h0, fun b z Δ hb hz hΔ L => ?_⟩
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have h2 : freeLog b z Δ 0 = 0 := by
      have : freeExponent b z Δ 0 = 0 := by unfold freeExponent cutExponent; exact sum_range_zero _
      unfold freeLog; rw [this, partition_none, pow_zero, Real.log_one]
    rw [h2, Nat.cast_zero, mul_zero, sub_zero, abs_zero]
    exact h0
  · exact h1 b z Δ hb hz hΔ L hL

/-- log Z_L^0 - Lp converges exponentially fast, uniformly for |b|, |z|, |Δ| ≤ R. -/
theorem freeLog_limit {R : ℝ} (hR : 1 ≤ R) : ∃ γ M C : ℝ, 0 < γ ∧ 0 ≤ C ∧ ∀ b z Δ : ℝ, |b| ≤ R → |z| ≤ R → |Δ| ≤ R →
    ∃ c, |c| ≤ M ∧ Tendsto (fun L : ℕ => freeLog b z Δ L - Chain.press Δ b z * L) atTop (𝓝 c) ∧ ∀ L : ℕ,
      freeLog b z Δ L - Chain.press Δ b z * L ≤ M ∧ |freeLog b z Δ L - Chain.press Δ b z * L - c| ≤ C * Real.exp (-(γ * L)) := by
  obtain ⟨d, E, hd, hE, H⟩ := second_diff hR
  obtain ⟨M, hM, h1⟩ := freeLog_linear (zero_le_one.trans hR)
  have hθ : Real.exp (-12*d) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hθ1 : 0 < 1 - Real.exp (-12*d) := by linarith
  refine ⟨12*d, M, (E + 4*M) / (1 - Real.exp (-12*d)) / (1 - Real.exp (-12*d)), by positivity, by positivity,
    fun b z Δ hb hz hΔ => ?_⟩
  have h2 := h1 b z Δ hb hz hΔ
  have h3 : ∀ n, |freeLog b z Δ (n+2) - freeLog b z Δ (n+1) - (freeLog b z Δ (n+1) - freeLog b z Δ n)| ≤
      (E + 4*M) * Real.exp (-12*d) ^ n := by
    rintro (_ | n)
    · have h4 := abs_le.1 (h2 0); have h5 := abs_le.1 (h2 1); have h6 := abs_le.1 (h2 2)
      push_cast at h4 h5 h6
      rw [pow_zero, mul_one, abs_le]
      constructor <;> linarith
    · rw [← Real.exp_nat_mul, show ((n+1:ℕ):ℝ) * (-12*d) = -12*d*(n+1) by push_cast; ring]
      exact (H b z Δ hb hz hΔ n).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  obtain ⟨c, hc, h4⟩ := linear_limit hθ h3 h2
  refine ⟨c, le_of_tendsto hc.abs (Eventually.of_forall h2), hc, fun L =>
    ⟨(le_abs_self _).trans (h2 L), (h4 L).trans (le_of_eq ?_)⟩⟩
  rw [← Real.exp_nat_mul, show (L:ℝ) * (-12*d) = -(12*d*L) by ring]
  ring

/-! ### The amplitude -/

/-- The amplitude A(b,z) at the anisotropy Δ: the limit of Z_L^0 e^{-Lp(b,z)}, the exponential of lim (log Z_L^0 - Lp). -/
def amplitude (Δ b z : ℝ) : ℝ := Real.exp (limUnder atTop fun L : ℕ => freeLog b z Δ L - Chain.press Δ b z * L)

/-- A(b,z) > 0. -/
theorem amplitude_pos (Δ b z : ℝ) : 0 < amplitude Δ b z := Real.exp_pos _

/-- A(b,-z) = A(b,z), by spin reversal. -/
theorem amplitude_even (Δ b z : ℝ) : amplitude Δ b (-z) = amplitude Δ b z := by
  unfold amplitude
  simp only [press_eq, revLog, pressure_even]

/-- Z_L^0 e^{-Lp} = exp(log Z_L^0 - Lp). -/
theorem free_scaled (Δ b z : ℝ) (L : ℕ) : partition (freeExponent b z Δ L) * Real.exp (-(L * Chain.press Δ b z)) =
    Real.exp (freeLog b z Δ L - Chain.press Δ b z * L) := by
  unfold freeLog
  rw [Real.exp_sub, Real.exp_log (partition_pos (free_self b z Δ L)), Real.exp_neg, div_eq_mul_inv, mul_comm (L:ℝ)]

/-- **Z_L^0 = e^{Lp(b,z)}(A(b,z) + O(e^{-γL}))** at real parameters (03_gibbs.tex:83-89), uniformly for |Δ|, |b|, |z| ≤ B. -/
theorem free_asymptotics (B : ℝ) : ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∀ Δ b z : ℝ, |Δ| ≤ B → |b| ≤ B → |z| ≤ B →
    C⁻¹ ≤ amplitude Δ b z ∧ amplitude Δ b z ≤ C ∧ ∀ L : ℕ,
      |partition (freeExponent b z Δ L) * Real.exp (-(L * Chain.press Δ b z)) - amplitude Δ b z| ≤ C * Real.exp (-(γ * L)) := by
  obtain ⟨γ, M, C, hγ, hC, H⟩ := freeLog_limit (R := |B| + 1) (by linarith [abs_nonneg B])
  have hM := Real.exp_pos M
  have hB : B ≤ |B| + 1 := by linarith [le_abs_self B]
  refine ⟨γ, C * Real.exp M + Real.exp M, hγ, by positivity, fun Δ b z hΔ hb hz => ?_⟩
  obtain ⟨c, hcM, hc, h1⟩ := H b z Δ (hb.trans hB) (hz.trans hB) (hΔ.trans hB)
  have hA : amplitude Δ b z = Real.exp c := by unfold amplitude; rw [hc.limUnder_eq]
  have hle : Real.exp M ≤ C * Real.exp M + Real.exp M := le_add_of_nonneg_left (by positivity)
  have hcM := abs_le.1 hcM
  rw [hA]
  refine ⟨?_, (Real.exp_le_exp.2 hcM.2).trans hle, fun L => ?_⟩
  · refine (inv_anti₀ hM hle).trans ?_
    rw [← Real.exp_neg]
    exact Real.exp_le_exp.2 hcM.1
  · rw [free_scaled]
    refine (real_exp_gap (Real.exp_le_exp.2 (h1 L).1) (Real.exp_le_exp.2 hcM.2)).trans ?_
    calc _ ≤ C * Real.exp (-(γ * L)) * Real.exp M := mul_le_mul_of_nonneg_right (h1 L).2 hM.le
      _ = C * Real.exp M * Real.exp (-(γ * L)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM.le) (Real.exp_pos _).le

theorem exp_tendsto {γ : ℝ} (hγ : 0 < γ) (C : ℝ) : Tendsto (fun L : ℕ => C * Real.exp (-(γ * L))) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hγ)).const_mul C
  rw [mul_zero] at h1
  exact h1

/-- Z_L^0 e^{-Lp} → A(b,z) and log Z_{n+1}^0 - log Z_n^0 → p(b,z). -/
theorem free_tendsto (Δ b z : ℝ) :
    Tendsto (fun L : ℕ => partition (freeExponent b z Δ L) * Real.exp (-(L * Chain.press Δ b z))) atTop (𝓝 (amplitude Δ b z)) ∧
    Tendsto (fun n => freeLog b z Δ (n+1) - freeLog b z Δ n) atTop (𝓝 (Chain.press Δ b z)) := by
  obtain ⟨γ, M, C, hγ, hC, H⟩ := freeLog_limit (R := max |b| (max |z| |Δ|) + 1) (by
    have := (abs_nonneg b).trans (le_max_left |b| (max |z| |Δ|)); linarith)
  obtain ⟨c, -, hc, -⟩ := H b z Δ (by linarith [le_max_left |b| (max |z| |Δ|)])
    (by linarith [le_max_left |z| |Δ|, le_max_right |b| (max |z| |Δ|)])
    (by linarith [le_max_right |z| |Δ|, le_max_right |b| (max |z| |Δ|)])
  constructor
  · simp only [free_scaled]
    unfold amplitude
    rw [hc.limUnder_eq]
    exact (Real.continuous_exp.tendsto c).comp hc
  · have h1 := ((hc.comp (tendsto_add_atTop_nat 1)).sub hc).add_const (Chain.press Δ b z)
    rw [sub_self, zero_add] at h1
    refine h1.congr fun n => ?_
    simp only [Function.comp_apply]
    push_cast
    ring

/-- A is continuous in (Δ, b, z). -/
theorem amplitude_continuous : Continuous fun q : ℝ × ℝ × ℝ => amplitude q.1 q.2.1 q.2.2 := by
  have hu : TendstoLocallyUniformly (fun (L : ℕ) (q : ℝ × ℝ × ℝ) =>
      Real.exp (freeLog q.2.1 q.2.2 q.1 L - Chain.press q.1 q.2.1 q.2.2 * L)) (fun q => amplitude q.1 q.2.1 q.2.2) atTop := by
    rw [Metric.tendstoLocallyUniformly_iff]
    intro ε hε q
    obtain ⟨γ, C, hγ, hC, h⟩ := free_asymptotics (max |q.1| (max |q.2.1| |q.2.2|) + 1)
    have ht := exp_tendsto hγ C
    have hc : Continuous fun q : ℝ × ℝ × ℝ => max |q.1| (max |q.2.1| |q.2.2|) := by fun_prop
    refine ⟨_, hc.continuousAt.eventually_lt_const (lt_add_one _), ?_⟩
    filter_upwards [ht.eventually_lt_const hε] with L hL y hy
    have hy' := le_of_lt (show max |y.1| (max |y.2.1| |y.2.2|) < _ from hy)
    have h2 := (h y.1 y.2.1 y.2.2 ((le_max_left _ _).trans hy') ((le_max_left _ _).trans ((le_max_right _ _).trans hy'))
      ((le_max_right _ _).trans ((le_max_right _ _).trans hy'))).2.2 L
    rw [free_scaled] at h2
    rw [dist_comm, Real.dist_eq]
    exact h2.trans_lt hL
  refine hu.continuous (Eventually.frequently (Eventually.of_forall fun L => Real.continuous_exp.comp (Continuous.sub ?_ ?_)))
  · exact freeLog_continuous (by fun_prop) (by fun_prop) (by fun_prop) L
  · have h1 : Continuous fun q : ℝ × ℝ × ℝ => Chain.press q.1 q.2.1 q.2.2 :=
      (pressure_joint (Z := ℝ × ℝ × ℝ) (b := fun q => q.2.1) (z := fun q => q.2.2) (Δ := fun q => q.1) (by fun_prop) (by fun_prop)
        (by fun_prop)).congr fun q => (press_eq _ _ _).symm
    exact h1.mul_const _

#print axioms free_asymptotics
#print axioms free_tendsto
#print axioms amplitude_continuous
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
