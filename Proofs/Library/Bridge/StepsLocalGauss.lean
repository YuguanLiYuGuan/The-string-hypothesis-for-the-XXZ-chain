import Bridge.StepsLocalWeak
import Mathlib.Algebra.Order.Chebyshev

/-!
A local limit theorem for weights on 0, ..., L.

`local_gauss`: if the moment generating function of (k-M)/√L converges to e^{ct²/2} for every real t, and the weights satisfy
q(k) ≤ CL^{-1/2} and Σ_k (q(k+1)-q(k))² ≤ CL^{-3/2}, then √L q(M) → (2πc)^{-1/2}.  By `weak_of_mgf` the mass of the window
|k-M| ≤ δ√L converges to the Gaussian mass of [-δ,δ].  In this window |q(k)-q(M)| ≤ (Cδ)^{1/2}L^{-1/2} by the Cauchy-Schwarz
inequality (`window_le`).  Divide by 2δ and let δ → 0.
-/

set_option autoImplicit false

noncomputable section
open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps

/-- The law of (k-m)/√L for the weights q on 0, ..., L. -/
def law (q : ℕ → ℝ) (m : ℝ) (L : ℕ) : Measure ℝ :=
  ∑ k ∈ range (L+1), ENNReal.ofReal (q k) • Measure.dirac (((k:ℝ) - m)/Real.sqrt L)

section Law
variable {q : ℕ → ℝ} (m : ℝ) {L : ℕ} (hq : ∀ k, 0 ≤ q k)

theorem law_integrable (f : ℝ → ℝ) : Integrable f (law q m L) :=
  integrable_finsetSum_measure.2 fun _ _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

include hq

theorem law_integral (f : ℝ → ℝ) : ∫ x, f x ∂(law q m L) = ∑ k ∈ range (L+1), q k * f (((k:ℝ) - m)/Real.sqrt L) := by
  rw [law, integral_finsetSum_measure fun _ _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hq k), smul_eq_mul]

theorem law_prob (h1 : ∑ k ∈ range (L+1), q k = 1) : IsProbabilityMeasure (law q m L) := by
  constructor
  rw [law, FunLike.coe_sum, Finset.sum_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hq k, h1, ENNReal.ofReal_one]

/-- The mass of [-δ,δ] is the sum of the weights with |k-M| ≤ ⌊δ√L⌋. -/
theorem law_window {M : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hL : 0 < L) (h : M + ⌊δ * Real.sqrt L⌋₊ ≤ L) :
    (law q M L).real (Set.Icc (-δ) δ) = ∑ k ∈ Icc (M - ⌊δ * Real.sqrt L⌋₊) (M + ⌊δ * Real.sqrt L⌋₊), q k := by
  have hs : 0 < Real.sqrt L := Real.sqrt_pos.2 (Nat.cast_pos.2 hL)
  rw [← integral_indicator_one measurableSet_Icc, law_integral M hq]
  have h1 : ∀ k : ℕ, ((k:ℝ) - M)/Real.sqrt L ∈ Set.Icc (-δ) δ ↔
      k ∈ Icc (M - ⌊δ * Real.sqrt L⌋₊) (M + ⌊δ * Real.sqrt L⌋₊) := fun k => by
    rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hs, div_le_iff₀ hs, mem_Icc]
    rcases le_total k M with hk | hk
    · rw [abs_of_nonpos (sub_nonpos.2 (Nat.cast_le.2 hk)), neg_sub, ← Nat.cast_sub hk, ← Nat.le_floor_iff (by positivity)]
      omega
    · rw [abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hk)), ← Nat.cast_sub hk, ← Nat.le_floor_iff (by positivity)]
      omega
  have h2 : ∀ k : ℕ, q k * (Set.Icc (-δ) δ).indicator (1 : ℝ → ℝ) (((k:ℝ) - M)/Real.sqrt L) =
      if k ∈ Icc (M - ⌊δ * Real.sqrt L⌋₊) (M + ⌊δ * Real.sqrt L⌋₊) then q k else 0 := fun k => by
    rw [Set.indicator_apply]
    simp only [h1, Pi.one_apply, mul_ite, mul_one, mul_zero]
  rw [sum_congr rfl fun k _ => h2 k, sum_ite_mem]
  congr 1
  ext k
  rw [mem_inter, mem_range, mem_Icc]
  omega
end Law

/-- (q(j)-q(i))² ≤ (j-i)Σ(q(k+1)-q(k))². -/
theorem osc_sq (q : ℕ → ℝ) {n i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    (q j - q i)^2 ≤ ((j:ℝ) - i) * ∑ k ∈ range n, (q (k+1) - q k)^2 := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := Ico i j) (f := fun k => q (k+1) - q k)
  rw [sum_Ico_sub q hij, Nat.card_Ico, Nat.cast_sub hij] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => sq_nonneg _)
    (sub_nonneg.2 (Nat.cast_le.2 hij)))
  rw [mem_Ico] at hk
  exact mem_range.2 (by omega)

/-- The sum over the window |k-M| ≤ d compared with (2d+1)q(M). -/
theorem window_le (q : ℕ → ℝ) {n M d : ℕ} (h1 : d ≤ M) (h2 : M + d ≤ n) :
    |∑ k ∈ Icc (M-d) (M+d), q k - (2*d+1) * q M| ≤ (2*d+1) * Real.sqrt (d * ∑ k ∈ range n, (q (k+1) - q k)^2) := by
  have h0 : 0 ≤ ∑ k ∈ range n, (q (k+1) - q k)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have h3 : ∀ k ∈ Icc (M-d) (M+d), |q k - q M| ≤ Real.sqrt (d * ∑ k ∈ range n, (q (k+1) - q k)^2) := fun k hk => by
    rw [mem_Icc] at hk
    refine Real.abs_le_sqrt ?_
    rcases le_total k M with h | h
    · rw [← neg_sub, neg_sq]
      refine (osc_sq q h (by omega : M ≤ n)).trans (mul_le_mul_of_nonneg_right ?_ h0)
      rw [← Nat.cast_sub h]; exact Nat.cast_le.2 (by omega)
    · refine (osc_sq q h (by omega : k ≤ n)).trans (mul_le_mul_of_nonneg_right ?_ h0)
      rw [← Nat.cast_sub h]; exact Nat.cast_le.2 (by omega)
  have h4 : ((Icc (M-d) (M+d)).card : ℝ) = 2*d+1 := by
    rw [Nat.card_Icc, show M+d+1-(M-d) = 2*d+1 by omega]; push_cast; ring
  calc |∑ k ∈ Icc (M-d) (M+d), q k - (2*d+1) * q M| = |∑ k ∈ Icc (M-d) (M+d), (q k - q M)| := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, h4]
    _ ≤ ∑ k ∈ Icc (M-d) (M+d), |q k - q M| := abs_sum_le_sum_abs _ _
    _ ≤ _ := (sum_le_card_nsmul _ _ _ h3).trans (le_of_eq (by rw [nsmul_eq_mul, h4]))

/-- The Gaussian mass of [-δ,δ] divided by 2δ. -/
theorem gauss_window {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    |(gaussianReal 0 c.toNNReal).real (Set.Icc (-δ) δ) / (2*δ) - (Real.sqrt (2*Real.pi*c))⁻¹| ≤
      (Real.sqrt (2*Real.pi*c))⁻¹ * (δ^2/(2*c)) := by
  have hv : c.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hc).ne'
  have hv' : (c.toNNReal : ℝ) = c := Real.coe_toNNReal c hc.le
  obtain ⟨a, ha⟩ : ∃ a, (Real.sqrt (2*Real.pi*c))⁻¹ = a := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [← ha]; positivity
  have hpdf : ∀ x, gaussianPDFReal 0 c.toNNReal x = a * Real.exp (-(x^2/(2*c))) := fun x => by
    rw [gaussianPDFReal, hv', ha, sub_zero, neg_div]
  have e1 : (gaussianReal 0 c.toNNReal).real (Set.Icc (-δ) δ) = ∫ x in Set.Icc (-δ) δ, gaussianPDFReal 0 c.toNNReal x := by
    rw [Measure.real, gaussianReal_apply_eq_integral 0 hv,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ => gaussianPDFReal_nonneg _ _ _)]
  have i1 : IntegrableOn (gaussianPDFReal 0 c.toNNReal) (Set.Icc (-δ) δ) := (integrable_gaussianPDFReal 0 _).integrableOn
  have e2 : ∀ r : ℝ, ∫ _ in Set.Icc (-δ) δ, r = 2*δ*r := fun r => by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring
  have i2 : ∀ r : ℝ, IntegrableOn (fun _ : ℝ => r) (Set.Icc (-δ) δ) := fun r => integrableOn_const (by simp)
  have b1 : 2*δ*(a*(1 - δ^2/(2*c))) ≤ ∫ x in Set.Icc (-δ) δ, gaussianPDFReal 0 c.toNNReal x := by
    rw [← e2]
    refine setIntegral_mono_on (i2 _) i1 measurableSet_Icc fun x hx => ?_
    rw [hpdf]
    refine mul_le_mul_of_nonneg_left ?_ ha0.le
    have h1 : x^2/(2*c) ≤ δ^2/(2*c) := div_le_div_of_nonneg_right (sq_le_sq' hx.1 hx.2) (by positivity)
    linarith [Real.add_one_le_exp (-(x^2/(2*c)))]
  have b2 : ∫ x in Set.Icc (-δ) δ, gaussianPDFReal 0 c.toNNReal x ≤ 2*δ*a := by
    rw [← e2]
    refine setIntegral_mono_on i1 (i2 _) measurableSet_Icc fun x _ => ?_
    rw [hpdf]
    refine mul_le_of_le_one_right ha0.le (Real.exp_le_one_iff.2 ?_)
    have : 0 ≤ x^2/(2*c) := by positivity
    linarith
  rw [e1, ha]
  generalize ∫ x in Set.Icc (-δ) δ, gaussianPDFReal 0 c.toNNReal x = G at b1 b2 ⊢
  have h2 : 0 ≤ a * (δ^2/(2*c)) := by positivity
  have h3 : G/(2*δ) ≤ a := (div_le_iff₀ (by positivity)).2 (by linarith)
  have h4 : a*(1 - δ^2/(2*c)) ≤ G/(2*δ) := (le_div_iff₀ (by positivity)).2 (by linarith)
  rw [abs_le]
  constructor <;> linarith

/-- One chain: √L q(M) and the mass of the window of half-width δ√L. -/
theorem window_mass {q : ℕ → ℝ} {L M : ℕ} {C δ : ℝ} (hL : 0 < L) (hC : 0 < C) (hδ : 0 < δ) (h0 : 0 ≤ q M)
    (hq : q M ≤ C / Real.sqrt L) (hd : ∑ k ∈ range (L+1), (q (k+1) - q k)^2 ≤ C / (L * Real.sqrt L))
    (h1 : ⌊δ * Real.sqrt L⌋₊ ≤ M) (h2 : M + ⌊δ * Real.sqrt L⌋₊ ≤ L) :
    |2*δ*(Real.sqrt L * q M) - ∑ k ∈ Icc (M - ⌊δ * Real.sqrt L⌋₊) (M + ⌊δ * Real.sqrt L⌋₊), q k| ≤
      C / Real.sqrt L + (2*δ + 1 / Real.sqrt L) * Real.sqrt (δ*C) := by
  have hL' : (0:ℝ) < L := Nat.cast_pos.2 hL
  have hs : 0 < Real.sqrt L := Real.sqrt_pos.2 hL'
  have b1 := Nat.floor_le (show 0 ≤ δ * Real.sqrt L by positivity)
  have b2 := Nat.lt_floor_add_one (δ * Real.sqrt L)
  have b3 := window_le q h1 (h2.trans (Nat.le_succ L))
  generalize ⌊δ * Real.sqrt L⌋₊ = d at h1 h2 b1 b2 b3 ⊢
  generalize ∑ k ∈ Icc (M-d) (M+d), q k = W at b3 ⊢
  have b4 : Real.sqrt (d * ∑ k ∈ range (L+1), (q (k+1) - q k)^2) ≤ Real.sqrt (δ*C) / Real.sqrt L := by
    rw [← Real.sqrt_div' _ hL'.le]
    refine Real.sqrt_le_sqrt ((mul_le_mul b1 hd (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans (le_of_eq ?_))
    field_simp
  have b5 : (2*d+1) * Real.sqrt (d * ∑ k ∈ range (L+1), (q (k+1) - q k)^2) ≤ (2*δ + 1 / Real.sqrt L) * Real.sqrt (δ*C) :=
    (mul_le_mul (show (2*d+1 : ℝ) ≤ 2*(δ*Real.sqrt L)+1 by linarith) b4 (Real.sqrt_nonneg _) (by positivity)).trans
      (le_of_eq (by field_simp))
  have b6 : |2*(δ*Real.sqrt L) - (2*d+1)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have b7 : |(2*(δ*Real.sqrt L) - (2*d+1)) * q M| ≤ C / Real.sqrt L := by
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left h0 b6).trans hq
  rw [show 2*δ*(Real.sqrt L * q M) - W = (2*(δ*Real.sqrt L) - (2*d+1)) * q M - (W - (2*d+1) * q M) by ring]
  exact (abs_sub _ _).trans (add_le_add b7 (b3.trans b5))

/-- **The local limit on the lattice.**  Let q_L ≥ 0 be weights on 0, ..., L with sum 1, all at most C/√L and with
Σ(q_L(k+1)-q_L(k))² ≤ C/L^{3/2}, and let M_L/L → ν in (0,1).  If Σ_k q_L(k)e^{t(k-M_L)/√L} → e^{ct²/2} for all real t, c > 0,
then √L q_L(M_L) → (2πc)^{-1/2}. -/
theorem local_gauss {q : ℕ → ℕ → ℝ} {M : ℕ → ℕ} {C c ν : ℝ} (hc : 0 < c) (hC : 0 < C) (h0 : ∀ L k, 0 ≤ q L k)
    (h1 : ∀ L, ∑ k ∈ range (L+1), q L k = 1) (hq : ∀ L, 1 ≤ L → ∀ k, q L k ≤ C / Real.sqrt L)
    (hd : ∀ L, 1 ≤ L → ∑ k ∈ range (L+1), (q L (k+1) - q L k)^2 ≤ C / (L * Real.sqrt L))
    (hν : 0 < ν) (hν1 : ν < 1) (hM : Tendsto (fun L => (M L : ℝ)/L) atTop (𝓝 ν))
    (hm : ∀ t : ℝ, Tendsto (fun L : ℕ => ∑ k ∈ range (L+1), q L k * Real.exp (t * (((k:ℝ) - M L)/Real.sqrt L))) atTop
      (𝓝 (Real.exp (c * t^2 / 2)))) :
    Tendsto (fun L : ℕ => Real.sqrt L * q L (M L)) atTop (𝓝 (Real.sqrt (2*Real.pi*c))⁻¹) := by
  have hsq : Tendsto (fun L : ℕ => Real.sqrt L) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  let μ : ℕ → ProbabilityMeasure ℝ := fun L => ⟨law (q L) (M L) L, law_prob _ (h0 L) (h1 L)⟩
  let γ : ProbabilityMeasure ℝ := ⟨gaussianReal 0 c.toNNReal, inferInstance⟩
  have hv' : (c.toNNReal : ℝ) = c := Real.coe_toNNReal c hc.le
  have hw : Tendsto μ atTop (𝓝 γ) := by
    refine weak_of_mgf (fun L t => law_integrable _ _) (fun t => integrable_exp_mul_gaussianReal t) fun t => ?_
    have e1 : ∫ x, Real.exp (t*x) ∂(gaussianReal 0 c.toNNReal) = Real.exp (c*t^2/2) := by
      have := congrFun (mgf_id_gaussianReal (μ := 0) (v := c.toNNReal)) t
      rwa [zero_mul, zero_add, hv'] at this
    change Tendsto (fun L => ∫ x, Real.exp (t*x) ∂(law (q L) (M L) L)) atTop
      (𝓝 (∫ x, Real.exp (t*x) ∂(gaussianReal 0 c.toNNReal)))
    rw [e1]
    exact (hm t).congr fun L => (law_integral _ (h0 L) _).symm
  have hin : ∀ δ : ℝ, 0 < δ → ∀ᶠ L : ℕ in atTop, 0 < L ∧ ⌊δ * Real.sqrt L⌋₊ ≤ M L ∧ M L + ⌊δ * Real.sqrt L⌋₊ ≤ L := fun δ hδ => by
    obtain ⟨r, hr, hr1, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r < ν ∧ r < 1-ν := by
      have h3 : 0 < min ν (1-ν) := lt_min hν (by linarith)
      exact ⟨min ν (1-ν)/2, by positivity, by linarith [min_le_left ν (1-ν)], by linarith [min_le_right ν (1-ν)]⟩
    have a1 := hM.eventually (lt_mem_nhds hr1)
    have a2 := hM.eventually (gt_mem_nhds (show ν < 1 - r by linarith))
    have a3 := (hsq.const_div_atTop δ).eventually (gt_mem_nhds hr)
    filter_upwards [a1, a2, a3, eventually_gt_atTop 0] with L b1 b2 b3 hL
    have hL' : (0:ℝ) < L := Nat.cast_pos.2 hL
    have hs : 0 < Real.sqrt L := Real.sqrt_pos.2 hL'
    have b4 : δ * Real.sqrt L ≤ r * L := by
      rw [div_lt_iff₀ hs] at b3
      nlinarith [Real.mul_self_sqrt hL'.le]
    rw [lt_div_iff₀ hL'] at b1
    rw [div_lt_iff₀ hL'] at b2
    have b5 := Nat.floor_le (show 0 ≤ δ * Real.sqrt L by positivity)
    refine ⟨hL, ?_, ?_⟩
    · exact_mod_cast (b5.trans (b4.trans b1.le))
    · have b6 : ((M L + ⌊δ * Real.sqrt L⌋₊ : ℕ) : ℝ) ≤ L := by push_cast; linarith
      exact_mod_cast b6
  have hG : ∀ δ : ℝ, 0 < δ → Tendsto (fun L : ℕ => ∑ k ∈ Icc (M L - ⌊δ * Real.sqrt L⌋₊) (M L + ⌊δ * Real.sqrt L⌋₊), q L k) atTop
      (𝓝 ((gaussianReal 0 c.toNNReal).real (Set.Icc (-δ) δ))) := fun δ hδ => by
    have hv : c.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hc).ne'
    have := nullSingletonClass_gaussianReal (μ := 0) hv
    have h3 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hw (E := Set.Icc (-δ) δ) (by
      rw [frontier_Icc (by linarith)]
      exact (Set.toFinite _).measure_zero (gaussianReal 0 c.toNNReal))
    refine ((ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 c.toNNReal) _)).comp h3).congr' ?_
    filter_upwards [hin δ hδ] with L hL
    exact law_window (h0 L) hδ.le hL.1 hL.2.2
  obtain ⟨φ, hφ⟩ : ∃ φ, (Real.sqrt (2*Real.pi*c))⁻¹ = φ := ⟨_, rfl⟩
  rw [hφ]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, d1, d2⟩ : ∃ δ : ℝ, 0 < δ ∧ Real.sqrt (δ*C) < ε/3 ∧ φ * (δ^2/(2*c)) < ε/3 := by
    have t1 : Tendsto (fun δ : ℝ => Real.sqrt (δ*C)) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Continuous fun δ : ℝ => Real.sqrt (δ*C) := by fun_prop
      simpa using (h3.tendsto 0).mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (fun δ : ℝ => φ * (δ^2/(2*c))) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Continuous fun δ : ℝ => φ * (δ^2/(2*c)) := by fun_prop
      simpa using (h3.tendsto 0).mono_left nhdsWithin_le_nhds
    have hε3 : 0 < ε/3 := by positivity
    have t3 : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    obtain ⟨δ, h3, h4, h5⟩ := (t3.and ((t1.eventually (gt_mem_nhds hε3)).and (t2.eventually (gt_mem_nhds hε3)))).exists
    exact ⟨δ, h3, h4, h5⟩
  have g1 := gauss_window hc hδ
  rw [hφ] at g1
  have g2 := hG δ hδ
  generalize (gaussianReal 0 c.toNNReal).real (Set.Icc (-δ) δ) = G at g1 g2
  have g3 : Tendsto (fun L : ℕ => C / Real.sqrt L + (2*δ + 1 / Real.sqrt L) * Real.sqrt (δ*C) +
      |∑ k ∈ Icc (M L - ⌊δ * Real.sqrt L⌋₊) (M L + ⌊δ * Real.sqrt L⌋₊), q L k - G|) atTop
      (𝓝 (0 + (2*δ + 0) * Real.sqrt (δ*C) + |G - G|)) :=
    ((hsq.const_div_atTop C).add ((tendsto_const_nhds.add (hsq.const_div_atTop 1)).mul_const _)).add (g2.sub_const G).abs
  rw [zero_add, add_zero, sub_self, abs_zero, add_zero] at g3
  have g4 : 2*δ*Real.sqrt (δ*C) < 2*δ*(ε/3 + ε/3 - φ * (δ^2/(2*c))) + 2*δ*(ε/3) := by nlinarith
  filter_upwards [hin δ hδ, g3.eventually (gt_mem_nhds g4)] with L hL h3
  have h4 := window_mass hL.1 hC hδ (h0 L _) (hq L hL.1 _) (hd L hL.1) hL.2.1 hL.2.2
  generalize ∑ k ∈ Icc (M L - ⌊δ * Real.sqrt L⌋₊) (M L + ⌊δ * Real.sqrt L⌋₊), q L k = W at h3 h4
  rw [Real.dist_eq]
  have h5 : |2*δ*(Real.sqrt L * q L (M L)) - G| < 2*δ*(ε - φ * (δ^2/(2*c))) := by
    have h6 := abs_add_le (2*δ*(Real.sqrt L * q L (M L)) - W) (W - G)
    rw [sub_add_sub_cancel] at h6
    linarith
  have h6 : |Real.sqrt L * q L (M L) - G/(2*δ)| < ε - φ * (δ^2/(2*c)) := by
    rw [show Real.sqrt L * q L (M L) - G/(2*δ) = (2*δ*(Real.sqrt L * q L (M L)) - G)/(2*δ) by field_simp, abs_div,
      abs_of_pos (show 0 < 2*δ by positivity), div_lt_iff₀ (by positivity)]
    exact h5.trans_eq (mul_comm _ _)
  have h7 := abs_add_le (Real.sqrt L * q L (M L) - G/(2*δ)) (G/(2*δ) - φ)
  rw [sub_add_sub_cancel] at h7
  linarith

#print axioms local_gauss

end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
