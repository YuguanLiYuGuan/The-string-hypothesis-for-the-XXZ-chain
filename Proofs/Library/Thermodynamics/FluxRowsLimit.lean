import XXZ.PhaseFourMinorUniform
import Mathlib.MeasureTheory.Integral.Prod

/-! Step 70, determinant §5. A retained row is indexed by its real centres.
The normalization uses the original half-length even when the subrow
contains no roots. -/
noncomputable section
open Filter Real Set MeasureTheory Metric
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Volume.Slice
open Angles
variable {l M : ℝ} {n : ℕ → ℕ} {S T : ℕ → Finset ℝ} {μ ν : Measure ℝ}


structure Row (l M : ℝ) (n : ℕ → ℕ) (S : ℕ → Finset ℝ) (μ : Measure ℝ) : Prop where
  lower : 0 < l
  ordered : l ≤ M
  bounded : ∀ᵐ x ∂μ, x ∈ Icc l M
  finite : IsFiniteMeasure μ
  inside : ∀ᶠ i in atTop, ∀ x ∈ S i, x ∈ Icc l M
  weak : ∀ f : ℝ →ᵇ ℝ, Tendsto (fun i => (∑ x ∈ S i, f x)/n i)
    atTop (𝓝 (∫ x, f x ∂μ))

theorem Row.extend (h : Row l M n S μ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc l M)) :
    ∃ g : ℝ →ᵇ ℝ, ∀ x ∈ Icc l M, g x = f x := by
  let u (x : ℝ) := max l (min M x)
  have hu (x : ℝ) : u x ∈ Icc l M :=
    ⟨le_max_left _ _,max_le h.ordered (min_le_left _ _)⟩
  let g : C(ℝ,ℝ) := ⟨f ∘ u,hf.comp_continuous (by unfold u; fun_prop) hu⟩
  obtain ⟨R,hr⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hb (x y : ℝ) : dist (g x) (g y) ≤ R+R := by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (hr _ (hu x)) (hr _ (hu y)))
  refine ⟨BoundedContinuousFunction.mkOfBound g _ hb,?_⟩
  intro x hx
  change f (u x) = _
  rw [show u x = x by unfold u; rw [min_eq_right hx.2,max_eq_right hx.1]]

theorem Row.test (h : Row l M n S μ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc l M)) :
    Tendsto (fun i => (∑ x ∈ S i, f x)/n i) atTop (𝓝 (∫ x, f x ∂μ)) := by
  obtain ⟨g,hg⟩ := h.extend hf
  have he : (∫ x, g x ∂μ) = ∫ x, f x ∂μ := integral_congr_ae (h.bounded.mono hg)
  rw [←he]
  refine (h.weak g).congr' ?_
  filter_upwards [h.inside] with i hi
  exact congrArg (fun x : ℝ => x / n i) (Finset.sum_congr rfl fun x hx => hg x (hi x hx))

theorem Row.integrable (h : Row l M n S μ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc l M)) :
    Integrable f μ := by
  haveI := h.finite
  obtain ⟨g,hg⟩ := h.extend hf
  exact (g.integrable μ).congr (h.bounded.mono hg)

theorem Row.count (h : Row l M n S μ) :
    Tendsto (fun i => ((S i).card:ℝ)/n i) atTop (𝓝 (μ.real univ)) := by
  simpa [integral_const,smul_eq_mul] using h.test (f:=fun _ => 1) continuousOn_const

def mean (S : ℕ → Finset ℝ) (n : ℕ → ℕ) (f : ℝ × ℝ → ℝ) (i : ℕ) (x : ℝ) :=
  (∑ y ∈ S i, f (x,y)) / n i

theorem mean_error (i : ℕ) (f : ℝ × ℝ → ℝ) (x x' : ℝ) {ε : ℝ}
    (h : ∀ y ∈ S i, dist (f (x,y)) (f (x',y)) ≤ ε) :
    dist (mean S n f i x) (mean S n f i x') ≤ ε * ((S i).card / (n i:ℝ)) := by
  rw [Real.dist_eq,mean,mean,← sub_div,abs_div,show |(n i:ℝ)| = n i from abs_of_nonneg (Nat.cast_nonneg _),
    ←Finset.sum_sub_distrib,←mul_div_assoc,mul_comm ε]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg _)
  simpa [nsmul_eq_mul,Real.dist_eq] using Finset.sum_le_sum h

end XXZ.Step70.Volume.Slice
end

/-! Uniformity of integration against a retained row when the evaluation
point moves anywhere on a compact arc. -/
noncomputable section
open Filter Real Set MeasureTheory Metric
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Volume.Slice
open Angles
variable {l M : ℝ} {n : ℕ → ℕ} {S T : ℕ → Finset ℝ} {μ ν : Measure ℝ}

variable {F : ℝ × ℝ → ℝ}
def profile (μ : Measure ℝ) (F : ℝ × ℝ → ℝ) (x : ℝ) := ∫ y, F (x,y) ∂μ

theorem test_slice (hf : ContinuousOn F ((Icc l M) ×ˢ (Icc l M)))
    {x : ℝ} (hx : x ∈ Icc l M) : ContinuousOn (fun y => F (x,y)) (Icc l M) :=
  hf.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hy => ⟨hx,hy⟩)

theorem Row.equi (h : Row l M n S μ) (hf : ContinuousOn F ((Icc l M) ×ˢ (Icc l M)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, ∀ x ∈ Icc l M, ∀ y ∈ Icc l M, dist x y < δ →
      dist (mean S n F i x) (mean S n F i y) ≤ ε := by
  let B := μ.real univ + 1
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hf)
    (ε/B) (div_pos hε hB)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h.inside,h.count.eventually_lt_const (show μ.real univ < B by unfold B;linarith)]
    with i hi hi' x hx y hy hxy
  have hh (z) (hz : z ∈ S i) : dist (F (x,z)) (F (y,z)) ≤ ε/B :=
    (hd (x:=(x,z)) (y:=(y,z)) ⟨hx,hi z hz⟩ ⟨hy,hi z hz⟩
      (by simpa [Prod.dist_eq,max_lt_iff,hδ] using hxy)).le
  exact (mean_error (n:=n) i F x y hh).trans
    ((mul_le_mul_of_nonneg_left hi'.le (div_pos hε hB).le).trans_eq (div_mul_cancel₀ ε hB.ne'))

theorem Row.pointwise (h : Row l M n S μ) (hf : ContinuousOn F ((Icc l M) ×ˢ (Icc l M)))
    {x : ℝ} (hx : x ∈ Icc l M) :
    Tendsto (fun i => mean S n F i x) atTop (𝓝 (profile μ F x)) :=
  h.test (test_slice hf hx)

theorem Row.oscillation (h : Row l M n S μ) (hf : ContinuousOn F ((Icc l M) ×ˢ (Icc l M)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ x ∈ Icc l M, ∀ y ∈ Icc l M, dist x y < δ →
        dist (profile μ F x) (profile μ F y) ≤ ε) ∧
      ∀ᶠ i in atTop, ∀ x ∈ Icc l M, ∀ y ∈ Icc l M, dist x y < δ →
        dist (mean S n F i x) (mean S n F i y) ≤ ε := by
  obtain ⟨δ,hδ,hd⟩ := h.equi hf hε
  refine ⟨δ,hδ,?_,hd⟩
  intro x hx y hy hxy
  exact le_of_tendsto ((h.pointwise hf hx).dist (h.pointwise hf hy))
    (hd.mono fun _ hi => hi x hx y hy hxy)

theorem Row.continuous (h : Row l M n S μ) (hf : ContinuousOn F ((Icc l M) ×ˢ (Icc l M))) :
    ContinuousOn (profile μ F) (Icc l M) := by
  refine UniformContinuousOn.continuousOn (Metric.uniformContinuousOn_iff.mpr ?_)
  intro ε hε
  obtain ⟨δ,hδ,hd,_⟩ := h.oscillation hf (half_pos hε)
  exact ⟨δ,hδ,fun _ hx _ hy hxy => (hd _ hx _ hy hxy).trans_lt (half_lt_self hε)⟩

theorem Row.uniform (h : Row l M n S μ) (hf : ContinuousOn F ((Icc l M) ×ˢ (Icc l M))) :
    TendstoUniformlyOn (mean S n F) (profile μ F) atTop (Icc l M) := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  obtain ⟨δ,hδ,hd,he⟩ := h.oscillation hf (show 0 < ε/4 by positivity)
  obtain ⟨Y,hY,hf',hsub⟩ := finite_cover_balls_of_compact
    (show IsCompact (Icc l M) from isCompact_Icc) hδ
  have hpt : ∀ᶠ i in atTop, ∀ y ∈ Y, dist (mean S n F i y) (profile μ F y) < ε/4 :=
    hf'.eventually_all.mpr fun y hy => Metric.tendsto_nhds.mp (h.pointwise hf (hY hy)) _ (by positivity)
  filter_upwards [he,hpt] with i hi ht x hx
  obtain ⟨y,hy,hyx⟩ := mem_iUnion₂.mp (hsub hx)
  have h1 := hd x hx y (hY hy) (mem_ball.mp hyx)
  have h2 := hi x hx y (hY hy) (mem_ball.mp hyx)
  have h3 := ht y hy
  rw [dist_comm] at h2 h3
  exact (dist_triangle _ (profile μ F y) _).trans_lt
    ((add_le_add h1 (dist_triangle _ (mean S n F i y) _)).trans_lt (by linarith))

end XXZ.Step70.Volume.Slice
end

/-! The two empirical rows may have different cardinalities and either
one can be empty. No independence of roots in a single state is used. -/
noncomputable section
open Filter Real Set MeasureTheory Metric
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Volume.Slice
open Angles
variable {l M : ℝ} {n : ℕ → ℕ} {S T : ℕ → Finset ℝ} {μ ν : Measure ℝ}


theorem Row.mean_congr (h : Row l M n S μ) {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : TendstoUniformlyOn f g atTop (Icc l M)) (hg : ContinuousOn g (Icc l M)) :
    Tendsto (fun i => (∑ x ∈ S i, f i x)/n i) atTop (𝓝 (∫ x, g x ∂μ)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let B := μ.real univ + 1
  have hB : 0 < B := by unfold B; positivity
  have he := div_pos (half_pos hε) hB
  filter_upwards [h.inside,h.count.eventually_lt_const (show μ.real univ < B by unfold B;linarith),
    Metric.tendstoUniformlyOn_iff.mp hf _ he, Metric.tendsto_nhds.mp (h.test hg) _ (half_pos hε)]
      with i hi hb hh hv
  refine (dist_triangle _ ((∑ x ∈ S i, g x)/n i) _).trans_lt ?_
  have h1 : dist ((∑ x ∈ S i, f i x) / n i) ((∑ x ∈ S i, g x) / n i) ≤ ε/2 := by
    have hu (x : ℝ) (hx : x ∈ S i) : dist (f i x) (g x) ≤ ε / 2 / B := by
      rw [dist_comm]; exact (hh x (hi x hx)).le
    have hc : (∑ x ∈ S i, |f i x-g x|) ≤ (S i).card*(ε/2/B) := by
      simpa only [Real.dist_eq,Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum hu
    rw [Real.dist_eq,←sub_div,abs_div,show |(n i:ℝ)| = n i from abs_of_nonneg (Nat.cast_nonneg _),
      ←Finset.sum_sub_distrib]
    refine (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans hc)
      (Nat.cast_nonneg _)).trans ?_
    rw [mul_div_right_comm]
    exact (mul_le_mul_of_nonneg_right hb.le he.le).trans_eq (mul_div_cancel₀ _ hB.ne')
  linarith only [h1,hv]

theorem Row.prod_bounded (h : Row l M n S μ) (h' : Row l M n T ν) :
    ∀ᵐ z ∂(μ.prod ν), z ∈ (Icc l M) ×ˢ (Icc l M) := by
  letI := h.finite
  letI := h'.finite
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr ?_
  exact h.bounded.mono fun _ hx => h'.bounded.mono fun _ hy => ⟨hx,hy⟩

theorem Row.prod_integrable (h : Row l M n S μ) (h' : Row l M n T ν)
    {F : ℝ × ℝ → ℝ} (hf : Continuous F) : Integrable F (μ.prod ν) := by
  letI := h.finite
  letI := h'.finite
  obtain ⟨R,hr⟩ := ((isCompact_Icc (a:=l) (b:=M)).prod (isCompact_Icc (a:=l) (b:=M))).exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const R).mono' hf.aestronglyMeasurable ((h.prod_bounded h').mono hr)

def mean2 (n : ℕ → ℕ) (S T : ℕ → Finset ℝ) (F : ℝ × ℝ → ℝ) (i : ℕ) :=
  (∑ x ∈ S i, ∑ y ∈ T i, F (x,y))/(n i:ℝ)^2

theorem Row.product (h : Row l M n S μ) (h' : Row l M n T ν)
    {F : ℝ × ℝ → ℝ} (hf : Continuous F) :
    Tendsto (mean2 n S T F) atTop (𝓝 (∫ z, F z ∂(μ.prod ν))) := by
  letI := h.finite
  letI := h'.finite
  have ht := h.mean_congr (h'.uniform hf.continuousOn) (h'.continuous hf.continuousOn)
  rw [integral_prod F (h.prod_integrable h' hf)]
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  simp only [mean,mean2,← Finset.sum_div, sq]
  ring

end XXZ.Step70.Volume.Slice
end

/-! Removing a fixed truncation only after convergence at that
truncation. The diagonal has measure zero even for two copies of the
same limiting submeasure. -/
noncomputable section
open Filter Real Set MeasureTheory Metric
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Volume.Slice
open Angles
variable {l M : ℝ} {n : ℕ → ℕ} {S T : ℕ → Finset ℝ} {μ ν : Measure ℝ}


def cutoff (j : ℕ) := exp (-(j:ℝ))

theorem cutoff_pos (j : ℕ) : 0 < cutoff j := exp_pos _
theorem cutoff_le (j : ℕ) : cutoff j ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))

theorem cutoff_limit : Tendsto cutoff atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

def cut (j : ℕ) (θ ψ : ℝ) (z : ℝ × ℝ) :=
  log (max (cutoff j) ‖detX z.1 θ - detX z.2 ψ‖)

theorem cut_continuous (j : ℕ) (θ ψ : ℝ) : Continuous (cut j θ ψ) := by
  unfold cut detX
  exact Continuous.log (by fun_prop) fun _ => ((cutoff_pos j).trans_le (le_max_left _ _)).ne'

theorem mean_cut (h : Row l M n S μ) (h' : Row l M n T ν) (j : ℕ) (θ ψ : ℝ) :
    Tendsto (mean2 n S T (cut j θ ψ)) atTop (𝓝 (∫ z, cut j θ ψ z ∂μ.prod ν)) :=
  h.product h' (cut_continuous _ _ _)

theorem logAt_cont (hl : 0 < l) (θ : ℝ) :
    ContinuousOn (logAt θ) (Icc l M) := by
  have h : Continuous (fun x : ℝ => ‖detX x θ‖) := by unfold detX; fun_prop
  exact h.continuousOn.log (by
    intro x hx
    have hx' := hl.trans_le hx.1
    have hd := detX_ne hx'.le le_rfl hx'.ne' θ 0
    exact norm_ne_zero_iff.mpr (by simpa [show detX 0 0 = 0 by simp [detX]] using hd))

theorem mean_log (h : Row l M n S μ) (θ : ℝ) :
    Tendsto (fun i => (∑ x ∈ S i, logAt θ x)/n i)
      atTop (𝓝 (∫ x, logAt θ x ∂μ)) :=
  h.test (logAt_cont h.lower _)

theorem diagonal_free {r t : DetRow} {C : ℝ} (hr : r.Bounded C) (ht : t.Bounded C)
    (hu : μ ≤ r.positive) (hv : ν ≤ t.positive) (θ ψ : ℝ) :
    ∀ᵐ z ∂(μ.prod ν), 0 < ‖detX z.1 θ - detX z.2 ψ‖ := by
  letI := hr.positive_finite
  letI := ht.positive_finite
  letI := isFiniteMeasure_of_le t.positive hv
  have hs : r.positive ≪ positiveAxis := withDensity_absolutelyContinuous _ _
  have hs' : t.positive ≪ positiveAxis := withDensity_absolutelyContinuous _ _
  have hd : μ.prod ν ≪ positivePair :=
    (Measure.absolutelyContinuous_of_le (Measure.prod_mono hu hv)).trans (hs.prod hs')
  have he : ∀ᵐ z ∂(μ.prod ν), 0 < z.1 ∧ 0 < z.2 ∧ z.1 ≠ z.2 :=
    hd.ae_le positivePair_ae
  exact he.mono fun _ hz =>
    norm_pos_iff.mpr (detX_ne hz.1.le hz.2.1.le hz.2.2 θ ψ)

theorem remove {r t : DetRow} {C : ℝ} (hr : r.Bounded C) (ht : t.Bounded C)
    (hu : μ ≤ r.positive) (hv : ν ≤ t.positive) (θ ψ : ℝ) :
    Tendsto (fun j => ∫ z, cut j θ ψ z ∂μ.prod ν)
      atTop (𝓝 (∫ z, logBetween θ ψ z ∂μ.prod ν)) := by
  letI := hr.positive_finite
  letI := ht.positive_finite
  letI := isFiniteMeasure_of_le t.positive hv
  have hi := (hr.logBetween_integrable ht θ ψ).mono_measure (Measure.prod_mono hu hv)
  refine tendsto_integral_of_dominated_convergence (fun z => |logBetween θ ψ z|)
    (fun j => (cut_continuous _ _ _).aestronglyMeasurable) hi.abs ?_ ?_
  · intro j
    filter_upwards [diagonal_free hr ht hu hv θ ψ] with z hz
    rw [Real.norm_eq_abs,cut,logBetween,logPair]
    rcases le_total (cutoff j) ‖detX z.1 θ-detX z.2 ψ‖ with h|h
    · exact le_of_eq (by rw [max_eq_right h])
    rw [max_eq_left h,abs_of_nonpos (log_nonpos (cutoff_pos j).le (cutoff_le j)),
      abs_of_nonpos (log_nonpos hz.le (h.trans (cutoff_le j)))]
    exact neg_le_neg (log_le_log hz h)
  filter_upwards [diagonal_free hr ht hu hv θ ψ] with z hz
  apply tendsto_const_nhds.congr'
  filter_upwards [cutoff_limit.eventually_lt_const hz] with j hj
  rw [cut,max_eq_right hj.le]
  rfl

end XXZ.Step70.Volume.Slice
end

/-! Passing from a fixed number of retained rows to the complete functional
in (15). The deletion rate is the actual complement of the retained mass. -/
noncomputable section
open Filter Real Set MeasureTheory Metric
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Volume.Slice
open Angles
variable {l M : ℝ} {n : ℕ → ℕ} {S T : ℕ → Finset ℝ} {μ ν : Measure ℝ}

variable {α C : ℝ} {k : ℕ} {R : ℕ → DetRow} {τ : ℕ → Measure ℝ}
  {Y : ℕ → ℕ → Finset ℝ}
open scoped BigOperators


structure Rows (l M C : ℝ) (k : ℕ) (n : ℕ → ℕ) (R : ℕ → DetRow)
    (Y : ℕ → ℕ → Finset ℝ) (τ : ℕ → Measure ℝ) : Prop where
  bound : ∀ j < k, (R j).Bounded C
  row : ∀ j < k, Row l M n (Y j) (τ j)
  empty : ∀ j, k ≤ j → τ j = 0
  dominated : ∀ j < k, τ j ≤ (R j).positive

theorem Rows.all_dominated (h : Rows l M C k n R Y τ) (j : ℕ) : τ j ≤ (R j).positive := by
  rcases lt_or_ge j k with hj|hj
  · exact h.dominated j hj
  rw [h.empty j hj]
  exact bot_le

theorem finite_window (α : ℝ) (R : ℕ → DetRow)
    (hz : ∀ j, k ≤ j → τ j = 0) :
    windowIntegral α R τ =
      (∑ i ∈ Finset.range k, windowSingle α (R i) (τ i)) +
        ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
          windowPair α (R i) (R j) (τ i) (τ j) := by
  let J := Finset.range k
  have h1 (i : ℕ) (hi : i ∉ J) : windowSingle α (R i) (τ i) = 0 := by
    have h := hz i (le_of_not_gt fun hx => hi (Finset.mem_range.mpr hx))
    simp [windowSingle,h]
  have h2 (z : ℕ × ℕ) (hu : z ∉ J ×ˢ J) :
      windowPair α (R z.1) (R z.2) (τ z.1) (τ z.2) = 0 := by
    by_cases hv : z.1 ∈ J
    · have hw : z.2 ∉ J := fun h' => hu (Finset.mem_product.mpr ⟨hv,h'⟩)
      have hh := hz z.2 (le_of_not_gt fun hx => hw (Finset.mem_range.mpr hx))
      simp [windowPair,windowMemberPair,hh]
    have hh := hz z.1 (le_of_not_gt fun hx => hv (Finset.mem_range.mpr hx))
    simp [windowPair,windowMemberPair,hh]
  rw [windowIntegral,tsum_eq_sum h1,tsum_eq_sum h2,Finset.sum_product]

theorem Rows.mass (h : Rows l M C k n R Y τ) :
    Tendsto (fun i => ((∑ j ∈ Finset.range k, (R j).len * (Y j i).card : ℕ):ℝ) / n i)
      atTop (𝓝 (retainedMass R τ)) := by
  have hz (j : ℕ) (hj : j ∉ Finset.range k) :
      (R j).len * (τ j).real univ = 0 := by
    simp [h.empty j (le_of_not_gt fun hx => hj (Finset.mem_range.mpr hx))]
  rw [retainedMass,tsum_eq_sum hz]
  simp only [Nat.cast_sum,Nat.cast_mul,Finset.sum_div,mul_div_assoc]
  exact tendsto_finsetSum _ fun j hj =>
    (h.row j (Finset.mem_range.mp hj)).count.const_mul _

theorem Rows.omitted (h : Rows l M C k n R Y τ)
    {q b : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hb : ∀ i, n i=q i+b i)
    (hq : ∀ᶠ i in atTop, q i = ∑ j ∈ Finset.range k, (R j).len * (Y j i).card) :
    Tendsto (fun i => (b i:ℝ)/n i) atTop (𝓝 (1-retainedMass R τ)) := by
  refine (h.mass.const_sub 1).congr' ?_
  filter_upwards [hq,hn.eventually (eventually_gt_atTop 0)] with i hi hp
  have ht : (n i:ℝ) = q i + b i := by exact_mod_cast hb i
  rw [←hi,sub_eq_iff_eq_add,←add_div,add_comm (b i:ℝ),← ht,div_self (by positivity)]

end XXZ.Step70.Volume.Slice
end

