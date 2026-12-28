import XXZ.PhaseFourGAngleRowLimit
import XXZ.PhaseFourGAngleProjection

/-! Step 70 §5.1. Weak convergence of the rational density measures as the
angle approaches an irrational number. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology ENNReal BoundedContinuousFunction
namespace XXZ.Step70.Angles

variable {α : ℝ} {μ : Measure Cylinder}

theorem prefixMeasure_finite (hα : α ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    IsFiniteMeasure (prefixMeasure α n) :=
  ⟨by rw [prefixMeasure_univ hα]; exact ENNReal.ofReal_lt_top⟩

theorem prefixMeasure_real (hα : α ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    (prefixMeasure α n).real univ = 2 - (state α n).remainder := by
  rw [measureReal_def,prefixMeasure_univ hα,← mass_used hα]
  exact ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _ => rowMass_nonneg hα i))

theorem integral_prefix (hα : α ∈ Ioo (0:ℝ) 1) (f : Cylinder →ᵇ ℝ) (n : ℕ) :
    (∫ x, f x ∂prefixMeasure α n) = ∑ i ∈ Finset.range n, ∫ x, f x ∂(state α i).rowMeasure α := by
  refine integral_finsetSum_measure fun i _ => ?_
  let := rowMeasure_finite hα i
  exact f.integrable ((state α i).rowMeasure α)

theorem prefix_continuousAt (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (f : Cylinder →ᵇ ℝ) (n : ℕ) :
    ContinuousAt (fun β => ∫ x, f x ∂prefixMeasure β n) α := by
  have hc : ContinuousAt (fun β => ∑ i ∈ Finset.range n, ∫ x, f x ∂(state β i).rowMeasure β) α :=
    tendsto_finsetSum _ (fun i _ => integral_rowMeasure_continuousAt hα hi f i)
  apply hc.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hα.1 hα.2] with β hβ
  exact integral_prefix hβ f n

theorem integral_prefix_error (hα : α ∈ Ioo (0:ℝ) 1) (f : Cylinder →ᵇ ℝ) (n : ℕ)
    (hm : μ univ ≤ 2) (hp : prefixMeasure α n ≤ μ) :
    dist (∫ x, f x ∂μ) (∫ x, f x ∂prefixMeasure α n) ≤ (state α n).remainder * ‖f‖ := by
  let := prefixMeasure_finite hα n
  let : IsFiniteMeasure μ := ⟨hm.trans_lt (by norm_num)⟩
  have hr : (μ - prefixMeasure α n).real univ ≤ (state α n).remainder := by
    have he : (μ - prefixMeasure α n).real univ + (prefixMeasure α n).real univ = μ.real univ := by
      rw [← measureReal_add_apply,Measure.sub_add_cancel_of_le hp]
    rw [prefixMeasure_real hα] at he
    have hm' : μ.real univ ≤ 2 := by
      simpa [measureReal_def] using ENNReal.toReal_mono (by norm_num) hm
    linarith
  have h := integral_add_measure (f.integrable (μ - prefixMeasure α n))
    (f.integrable (prefixMeasure α n))
  rw [Measure.sub_add_cancel_of_le hp] at h
  rw [dist_eq_norm,h,add_sub_cancel_right]
  exact (f.norm_integral_le_mul_norm _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))

theorem tendsto_integral_of_prefix {ι : Type*} {l : Filter ι} {β : ι → ℝ} {ν : ι → Measure Cylinder}
    (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (hb : Tendsto β l (𝓝 α))
    (hm : ∀ᶠ i in l, ν i univ ≤ 2)
    (hp : ∀ n, ∀ᶠ i in l, prefixMeasure (β i) n ≤ ν i) (f : Cylinder →ᵇ ℝ) :
    Tendsto (fun i => ∫ x, f x ∂ν i) l (𝓝 (∫ x, f x ∂candidate α)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht : Tendsto (fun n => (state α n).remainder * ‖f‖) atTop (𝓝 0) := by
    simpa using (remainder_zero_limit hi).mul_const ‖f‖
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))).exists
  have hc := (prefix_continuousAt hα hi f n).tendsto.comp hb
  filter_upwards [hm,hp n,hb.eventually (Ioo_mem_nhds hα.1 hα.2),
    hb.eventually (state_eventually_same hi n),
    Metric.tendsto_nhds.mp hc (ε/3) (by positivity)] with i hm' hp' hβ he hmid
  have h1 := integral_prefix_error hβ f n hm' hp'
  rw [he] at h1
  have h2 := integral_prefix_error hα f n (candidate_univ hα hi).le (prefixMeasure_le α n)
  rw [dist_comm] at h2
  exact (dist_triangle4 _ _ _ _).trans_lt (show dist (∫ x, f x ∂ν i)
    (∫ x, f x ∂prefixMeasure (β i) n) + dist (∫ x, f x ∂prefixMeasure (β i) n)
    (∫ x, f x ∂prefixMeasure α n) + dist (∫ x, f x ∂prefixMeasure α n)
    (∫ x, f x ∂candidate α) < ε by
      change (state α n).remainder * ‖f‖ < ε/3 at hn
      simp only [Function.comp_apply] at hmid
      linarith)

theorem tendsto_rationalCandidate {ι : Type*} {l : Filter ι} {β : ι → ℝ} {s r : ι → ℕ}
    (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (hb : Tendsto β l (𝓝 α))
    (hq : ∀ᶠ i in l, 0 < s i ∧ β i * s i = r i ∧ Nat.Coprime (r i) (s i))
    (f : Cylinder →ᵇ ℝ) :
    Tendsto (fun i => ∫ x, f x ∂rationalCandidate (β i) (s i)) l
      (𝓝 (∫ x, f x ∂candidate α)) := by
  have he : ∀ᶠ i in l, β i ∈ Ioo (0:ℝ) 1 := hb.eventually (Ioo_mem_nhds hα.1 hα.2)
  refine tendsto_integral_of_prefix (ν := fun i => rationalCandidate (β i) (s i)) hα hi hb ?_ ?_ f
  · filter_upwards [hq,he] with i hq' he'
    rw [rationalCandidate_univ he' hq'.1 hq'.2.1 hq'.2.2]
    exact (ENNReal.ofReal_le_ofReal (sub_le_self (2:ℝ) (show 0 ≤ 2/(s i:ℝ) by positivity))).trans_eq (by norm_num)
  · intro n
    filter_upwards [hq,he,hb.eventually (state_eventually_same hi n)] with i hq' he' hst
    have hs := (state (β i) n).sum_le_den (state_active he' n) hq'.1 hq'.2.1
    rw [hst] at hs
    exact prefix_le_rationalCandidate _ (by have := state_size hi n; omega)

theorem tendsto_irrationalCandidate {ι : Type*} {l : Filter ι} {β : ι → ℝ}
    (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (hb : Tendsto β l (𝓝 α))
    (hq : ∀ᶠ i in l, Irrational (β i)) (f : Cylinder →ᵇ ℝ) :
    Tendsto (fun i => ∫ x, f x ∂candidate (β i)) l (𝓝 (∫ x, f x ∂candidate α)) := by
  refine tendsto_integral_of_prefix (ν := fun i => candidate (β i)) hα hi hb ?_ (fun n => Eventually.of_forall
    (fun i => prefixMeasure_le _ n)) f
  filter_upwards [hq,hb.eventually (Ioo_mem_nhds hα.1 hα.2)] with i hi' hβ
  exact (candidate_univ hβ hi').le

def irrationalMeasure (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) : FiniteMeasure Cylinder :=
  ⟨candidate α,candidate_finite hα hi⟩

def rationalMeasure {r s : ℕ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hs : 0 < s) (he : α*s = r) (hr : Nat.Coprime r s) : FiniteMeasure Cylinder :=
  ⟨rationalCandidate α s,⟨by
    rw [rationalCandidate_univ hα hs he hr]
    exact ENNReal.ofReal_lt_top⟩⟩

theorem weak_rational_to_irrational {ι : Type*} {l : Filter ι} {β : ι → ℝ} {s r : ι → ℕ}
    (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (hb : Tendsto β l (𝓝 α))
    (hβ : ∀ i, β i ∈ Ioo (0:ℝ) 1)
    (hq : ∀ i, 0 < s i ∧ β i * s i = r i ∧ Nat.Coprime (r i) (s i)) :
    Tendsto (fun i => rationalMeasure (hβ i) (hq i).1 (hq i).2.1 (hq i).2.2)
      l (𝓝 (irrationalMeasure hα hi)) :=
  FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
    (tendsto_rationalCandidate hα hi hb (Eventually.of_forall hq))

theorem weak_irrational_to_irrational {ι : Type*} {l : Filter ι} {β : ι → ℝ}
    (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (hb : Tendsto β l (𝓝 α))
    (hβ : ∀ i, β i ∈ Ioo (0:ℝ) 1) (hq : ∀ i, Irrational (β i)) :
    Tendsto (fun i => irrationalMeasure (hβ i) (hq i)) l (𝓝 (irrationalMeasure hα hi)) :=
  FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
    (tendsto_irrationalCandidate hα hi hb (Eventually.of_forall hq))

end XXZ.Step70.Angles
