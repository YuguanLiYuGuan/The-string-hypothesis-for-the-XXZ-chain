import XXZ.PhaseFourTrackJoint
import XXZ.PhaseThreeParameterPositive
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-! 93B §10. The zero measure in the Δ plane is defined directly from
the divisor of the primitive polynomial. The shift k ↦ k+2 in the old
probability measure is accounted for only in the comparison theorem.
The finite measure is defined even when the polynomial is constant. -/
noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology NNReal ENNReal
namespace XXZ.Paper93B
open Step70 Arithmetic Step37

def zeros (n : ℕ) : FiniteMeasure ℂ :=
  ⟨ENNReal.ofReal ((Near.W n)⁻¹) • rootSum (polyC (xxzPoly n)).roots, by
    constructor
    rw [Measure.smul_apply, rootSum_univ, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)⟩

theorem zeros_real (n : ℕ) (s : Set ℂ) :
    (zeros n : Measure ℂ).real s =
      (rootSum (polyC (xxzPoly n)).roots).real s / Near.W n := by
  have h : 0 ≤ Near.W n := mul_nonneg (Step22.states_pos _).le (sq_nonneg _)
  rw [Measure.real,zeros,FiniteMeasure.toMeasure_mk,Measure.smul_apply,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr h),
    Measure.real,div_eq_mul_inv,mul_comm]

theorem total_zeros (n : ℕ) :
    (zeros n : Measure ℂ).real univ = density n := by
  rw [zeros_real, Measure.real,rootSum_univ,card_roots_polyC,xxzPoly_degree,
    ENNReal.toReal_natCast,density]

theorem zeros_eq (k : ℕ) :
    zeros (k+2) = (density (k+2)).toNNReal • (jointLaw k).toFiniteMeasure := by
  have hM : 0 < M (k+2) := by rw [← xxzPoly_degree];exact xxzPoly_pos (by omega)
  have hW : 0 < Near.W (k+2) := mul_pos (Step22.states_pos _) (by positivity)
  have hp : 0 ≤ density (k+2) := le_trans (by norm_num) (density_mem (n:=k+2) (by omega)).1
  apply Subtype.ext
  change (zeros (k+2) : Measure ℂ) = (density (k+2)).toNNReal • (jointLaw k : Measure ℂ)
  ext s _
  rw [zeros,FiniteMeasure.toMeasure_mk,Measure.smul_apply,smul_eq_mul,
    ENNReal.ofReal_inv_of_pos hW, jointLaw,rootLaw,
    ProbabilityMeasure.coe_mk,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,
    ENNReal.smul_def,smul_eq_mul,xxzPoly_degree,← mul_assoc,ENNReal.coe_nnreal_eq,Real.coe_toNNReal _ hp,
    density,ENNReal.ofReal_div_of_pos hW,ENNReal.ofReal_natCast]
  have hne : (M (k+2) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM.ne'
  rw [div_eq_mul_inv,mul_comm (M (k+2) : ℝ≥0∞),mul_assoc _ (M (k+2) : ℝ≥0∞),
    ENNReal.mul_inv_cancel hne (by simp),mul_one]

theorem uniform_zeros {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ x ∈ Icc (-1:ℝ) 1,
      c ≤ (zeros n : Measure ℂ).real (ball (x:ℂ) r) := by
  obtain ⟨c,hc,h⟩ := Joint.orders hr
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with n hn hn' x hx
  rw [zeros_real,le_div_iff₀ (show 0 < Near.W n from mul_pos (Step22.states_pos _)
    (by have : 0 < n := by omega
        positivity))]
  exact hn x hx

theorem disk_zeros {B : Set ℂ} (hB : IsOpen B)
    (hx : ∃ x ∈ Icc (-1:ℝ) 1, (x:ℂ) ∈ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ (zeros n : Measure ℂ).real B := by
  obtain ⟨x,hx,hx'⟩ := hx
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp hB _ hx'
  obtain ⟨c,hc,h⟩ := uniform_zeros hr
  exact ⟨c,hc,h.mono fun _ hn => (hn x hx).trans (measureReal_mono hr')⟩

theorem density_bounds {n : ℕ} (hn : 2 ≤ n) :
    density n ∈ Icc (1/8:ℝ) 2 := by
  have hw : 0 < Near.W n := mul_pos (Step22.states_pos _)
    (by have : 0 < n := by omega
        positivity)
  refine ⟨(density_mem hn).1, (div_le_iff₀ hw).mpr ?_⟩
  rw [Near.W, ←mul_assoc]
  exact Step61.Fixed.Uniform.degree_two hn

end XXZ.Paper93B
end

/-! 93B Theorem 10.2, divisor part. Work on the one point compactification
of ℂ. Use the proved tightness of the divisor probabilities only. In particular
this argument makes no tightness assumption about the eigenline measures.

Library: Mathlib v4.36.0, onePointEquivSphereOfFinrankEq
(B. Kjos-Hanssen, O. Nash), FiniteMeasure.continuous_map. -/
noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology NNReal ENNReal
namespace XXZ.Paper93B
open Step70 Arithmetic Step37
scoped instance : MeasurableSpace (OnePoint ℂ) := borel _
scoped instance : BorelSpace (OnePoint ℂ) := ⟨rfl⟩
scoped instance : TopologicalSpace.MetrizableSpace (OnePoint ℂ) :=
  (onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ)
    (by simp [Complex.finrank_real_complex])).isEmbedding.metrizableSpace

def sphereZeros (n : ℕ) : FiniteMeasure (OnePoint ℂ) :=
  (zeros n).map OnePoint.some

def plane (ν : FiniteMeasure (OnePoint ℂ)) : Measure ℂ :=
  (ν : Measure (OnePoint ℂ)).comap OnePoint.some

theorem plane_push (μ : FiniteMeasure ℂ) :
    plane (μ.map OnePoint.some) = (μ : Measure ℂ) := by
  rw [plane,FiniteMeasure.toMeasure_map]
  exact OnePoint.isOpenEmbedding_coe.measurableEmbedding.comap_map _

theorem plane_zeros (n : ℕ) : plane (sphereZeros n) = (zeros n : Measure ℂ) :=
  plane_push _

theorem spherical_tendsto {j : ℕ → ℕ} {μ : ProbabilityMeasure ℂ}
    (hw : Tendsto (jointLaw ∘ j) atTop (𝓝 μ))
    {q : ℝ} (ht : Tendsto (fun k => density (j k+2)) atTop (𝓝 q)) :
    Tendsto (fun k => sphereZeros (j k+2)) atTop
      (𝓝 ((q.toNNReal • μ.toFiniteMeasure).map OnePoint.some)) := by
  have ht' := (tendsto_real_toNNReal ht).smul
    ((ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds _).mp hw)
  simp only [sphereZeros,zeros_eq]
  exact FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht' OnePoint.continuous_coe

/-- We extract q and the normalized law along the same subsequence. -/
theorem extract (i : ℕ → ℕ) (hi : Tendsto i atTop atTop) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure ℂ) (q : ℝ), StrictMono φ ∧ q ∈ Icc (1/8:ℝ) 2 ∧
      Tendsto (jointLaw ∘ (fun k => i (φ k) - 2)) atTop (𝓝 μ) ∧
      Tendsto (fun k => density (i (φ k)-2+2)) atTop (𝓝 q) ∧
      Tendsto ((sphereZeros ∘ i) ∘ φ) atTop
        (𝓝 ((q.toNNReal • μ.toFiniteMeasure).map OnePoint.some)) := by
  obtain ⟨μ,φ,hφ,hm⟩ := Near.jointLaw_subsequence (fun i' => i i' - 2)
  obtain ⟨q,hq,ψ,hψ,ht⟩ := isCompact_Icc.tendsto_subseq
    (x:=fun k => density (i (φ k)-2+2)) (fun k => density_bounds (by omega))
  refine ⟨φ ∘ ψ,μ,q,hφ.comp hψ,hq,hm.comp hψ.tendsto_atTop,ht,?_⟩
  have e := spherical_tendsto (j:=fun k => i (φ (ψ k))-2)
    (μ:=μ) (q:=q) (hm.comp hψ.tendsto_atTop) ht
  refine e.congr' ?_
  filter_upwards [(hi.comp (hφ.comp hψ).tendsto_atTop).eventually (eventually_ge_atTop 2)]
    with k hk
  change 2 ≤ i (φ (ψ k)) at hk
  simp only [Function.comp_apply,Nat.sub_add_cancel hk]

theorem sphere_subsequence (i : ℕ → ℕ) (hi : Tendsto i atTop atTop) :
    ∃ ν : FiniteMeasure (OnePoint ℂ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto ((sphereZeros ∘ i) ∘ φ) atTop (𝓝 ν) := by
  obtain ⟨φ,μ,q,hφ,-,-,-,ht⟩ := extract i hi
  exact ⟨_,φ,hφ,ht⟩

theorem sphere_limit {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {ν : FiniteMeasure (OnePoint ℂ)}
    (hw : Tendsto (sphereZeros ∘ i) atTop (𝓝 ν)) :
    ∃ (j : ℕ → ℕ) (μ : ProbabilityMeasure ℂ) (q : ℝ),
      Tendsto j atTop atTop ∧ q ∈ Icc (1/8:ℝ) 2 ∧
      Tendsto (jointLaw ∘ j) atTop (𝓝 μ) ∧
      Tendsto (fun k => density (j k+2)) atTop (𝓝 q) ∧
      ν = (q.toNNReal • μ.toFiniteMeasure).map OnePoint.some ∧
      plane ν = q.toNNReal • (μ : Measure ℂ) := by
  obtain ⟨φ,μ,q,hφ,hq,hm,ht,he⟩ := extract i hi
  have hv := tendsto_nhds_unique (hw.comp hφ.tendsto_atTop) he
  refine ⟨fun k => i (φ k)-2,μ,q,?_,hq,hm,ht,hv,?_⟩
  · apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [(hi.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop (b+2))] with k hk
    change b + 2 ≤ i (φ k) at hk
    omega
  · rw [hv,plane_push,FiniteMeasure.toMeasure_smul]
    rfl

end XXZ.Paper93B
end

/-! 93B §10, Theorem 10.2 for m_n. In the probability normalization
one has q U(x)=G(α). Subtract the identity at α=1/2 before changing
measure. The two exceptional points of the logarithm are null. -/
noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology NNReal ENNReal
namespace XXZ.Paper93B
open Step70 Arithmetic Step37 Step70.Angles

theorem typical_J : Relative.TypicalJ :=
  Step65.typical Step65.Station.integrated (Step65.Station.system.windows' Joint.statistics)

def logRatio (x : ℝ) (z : ℂ) := Real.log ‖((x:ℂ)-z)/z‖

theorem ratio_kernel (x : ℝ) (z : ℂ) (hx : 0 < gap x z) (h0 : 0 < gap 0 z) :
    logRatio x z = kernel x z - kernel 0 z := by
  have hx' : 0 < ‖2*(x:ℂ)-2*z‖ := hx
  have hz : 0 < ‖2*z‖ := by simpa [gap] using h0
  have he : ((x:ℂ)-z)/z = (2*(x:ℂ)-2*z)/(2*z) := by
    rw [←mul_sub,mul_div_mul_left _ _ (two_ne_zero : (2:ℂ) ≠ 0)]
  rw [logRatio,he,norm_div,Real.log_div hx'.ne' hz.ne',kernel,kernel]
  simp

theorem ratio_integral {j : ℕ → ℕ} {μ : ProbabilityMeasure ℂ} {q : ℝ}
    (hj : Tendsto j atTop atTop) (hw : Tendsto (jointLaw ∘ j) atTop (𝓝 μ))
    (ht : Tendsto (fun k => density (j k+2)) atTop (𝓝 q))
    (hq : 0 < q) (a : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) :
    Integrable (logRatio (point a)) (q.toNNReal • (μ:Measure ℂ)) ∧
    G a = ∫ z, logRatio (point a) z ∂(q.toNNReal • (μ:Measure ℂ)) := by
  obtain ⟨he,hi,hx⟩ := Typical.identify typical_J hj hw ht a ha
  have h := Typical.identify typical_J hj hw ht (1/2) (by constructor <;> norm_num)
  have hh : point (1/2) = 0 := by rw [point,← div_eq_mul_one_div,Real.cos_pi_div_two]
  rw [hh,G_half] at h
  obtain ⟨h0,hj0,hx0⟩ := h
  have eq : logRatio (point a) =ᵐ[(μ:Measure ℂ)] (fun z => kernel (point a) z - kernel 0 z) := by
    filter_upwards [he,h0] with z hz hz0
    exact ratio_kernel _ _ hz hz0
  refine ⟨((hi.sub hj0).congr eq.symm).smul_measure_nnreal,?_⟩
  rw [integral_smul_nnreal_measure,integral_congr_ae eq,integral_sub hi hj0]
  change G a = (q.toNNReal:ℝ) * (U μ (point a)-U μ 0)
  rw [Real.coe_toNNReal _ hq.le,mul_sub,hx,hx0,sub_zero]

/-- Every spherical subsequential limit of the actual zero measures:
the real-axis identity and the inclusion of the closed real segment.
There is no assumption of convergence of the masses. -/
theorem zero_limit {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {ν : FiniteMeasure (OnePoint ℂ)}
    (hw : Tendsto (sphereZeros ∘ i) atTop (𝓝 ν)) :
    (∀ a ∈ Ioo (0:ℝ) 1, Integrable (logRatio (point a)) (plane ν) ∧
      G a = ∫ z, logRatio (point a) z ∂plane ν) ∧
    ∀ x ∈ Icc (-1:ℝ) 1, (x:ℂ) ∈ (plane ν).support := by
  obtain ⟨j,μ,q,hj,hq,hm,ht,-,he⟩ := sphere_limit hi hw
  have hp : 0 < q := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/8) hq.1
  rw [he]
  refine ⟨ratio_integral hj hm ht hp,?_⟩
  intro x hx
  rw [Measure.mem_support_iff_forall]
  intro s hs
  have hl := (Measure.mem_support_iff_forall _).mp (Joint.support hj hm x hx) s hs
  rw [Measure.smul_apply,ENNReal.smul_def,smul_eq_mul]
  exact ENNReal.mul_pos (by exact_mod_cast (Real.toNNReal_pos.mpr hp).ne') hl.ne'

theorem dimension {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {ν : FiniteMeasure (OnePoint ℂ)}
    (hw : Tendsto (sphereZeros ∘ i) atTop (𝓝 ν))
    {a : ℚ} (ha : (a:ℝ) ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun r => Real.log ((plane ν).real (ball (point a:ℂ) r)) / Real.log r)
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
  obtain ⟨j,μ,q,hj,hq,hm,-,-,he⟩ := sphere_limit hi hw
  have hp : 0 < q := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/8) hq.1
  have hv := (Poisson.log_const_div (Real.log q)).add (Joint.dimension ha hj hm)
  rw [zero_add] at hv
  refine hv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hx := Joint.support hj hm _ (Ioo_subset_Icc_self (point_mem ha))
  have hl := (Measure.mem_support_iff_forall _).mp hx _ (ball_mem_nhds _ (show 0<r from hr))
  have hh : 0 < (μ:Measure ℂ).real (ball (point a:ℂ) r) := ENNReal.toReal_pos hl.ne' (measure_ne_top _ _)
  rw [he,measureReal_nnreal_smul_apply,Real.coe_toNNReal _ hp.le,
    Real.log_mul hp.ne' hh.ne',add_div]

end XXZ.Paper93B
end
