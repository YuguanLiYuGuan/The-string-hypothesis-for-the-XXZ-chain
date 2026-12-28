import XXZ.PhaseFourGAngleLogProduct

/-! Step 70 determinant §6. Continuity for arbitrary pairs of ordinary
rows with varying member or endpoint angles, and for one-point terms. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace XXZ.Step70.Angles

variable {α : ℝ}

theorem detX_ne {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hne : x ≠ y) (θ ψ : ℝ) :
    detX x θ - detX y ψ ≠ 0 := by
  have h := abs_pos.mpr (sub_ne_zero.mpr hne)
  exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (detX_dist hx hy θ ψ).1)

theorem logPair_continuousAt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hne : x ≠ y)
    {θ ψ : ℝ → ℝ} (hθ : ContinuousAt θ α) (hψ : ContinuousAt ψ α) :
    ContinuousAt (fun β => logPair (θ β) (ψ β) x y) α := by
  have hc : ContinuousAt (fun β => ‖detX x (θ β) - detX y (ψ β)‖) α := by
    unfold detX
    fun_prop
  exact hc.log (norm_ne_zero_iff.mpr (detX_ne hx hy hne (θ α) (ψ α)))

theorem logPair_measurable (θ ψ : ℝ) :
    Measurable (fun z : ℝ × ℝ => logPair θ ψ z.1 z.2) := by
  unfold logPair detX
  fun_prop

def pairIntegral (f g : ℝ → ℝ) (θ ψ : ℝ) :=
  ∫ z : ℝ × ℝ, f z.1 * g z.2 * logPair θ ψ z.1 z.2 ∂positivePair

def singleIntegral (f : ℝ → ℝ) (θ : ℝ) :=
  ∫ x, f x * log ‖detX x θ‖ ∂positiveAxis

theorem pairIntegral_continuousAt {θ ψ : ℝ → ℝ} (hθ : ContinuousAt θ α)
    (hψ : ContinuousAt ψ α) {f g : ℝ → ℝ → ℝ} {M N : ℝ}
    (hm : ∀ β, Measurable (f β)) (hn : ∀ β, Measurable (g β))
    (hf : ∀ x, ContinuousAt (fun β => f β x) α)
    (hg : ∀ x, ContinuousAt (fun β => g β x) α)
    (hF : ∀ᶠ β in 𝓝 α, ∀ x, |f β x| ≤ M * exp (-|x|))
    (hG : ∀ᶠ β in 𝓝 α, ∀ x, |g β x| ≤ N * exp (-|x|)) :
    ContinuousAt (fun β => pairIntegral (f β) (g β) (θ β) (ψ β)) α := by
  unfold pairIntegral
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => (M*N) * weightedPair z) ?_ ?_ (weightedPair_positive_integrable.const_mul _) ?_
  · exact Eventually.of_forall fun β =>
      ((((hm β).comp measurable_fst).mul ((hn β).comp measurable_snd)).mul
        (logPair_measurable (θ β) (ψ β))).aestronglyMeasurable
  · filter_upwards [hF,hG] with β hb hc
    filter_upwards [positivePair_ae] with z hz
    have h := mul_le_mul (hb z.1) (hc z.2) (abs_nonneg _) ((abs_nonneg _).trans (hb z.1))
    rw [Real.norm_eq_abs,abs_mul,abs_mul,weightedPair]
    refine (mul_le_mul h (logPair_bound hz.1.le hz.2.1.le hz.2.2 _ _)
      (abs_nonneg _) (le_trans (by positivity) h)).trans_eq ?_
    ring
  · filter_upwards [positivePair_ae] with z hz
    exact (((hf z.1).mul (hg z.2)).mul
      (logPair_continuousAt hz.1.le hz.2.1.le hz.2.2 hθ hψ)).tendsto

theorem singleIntegral_continuousAt {θ : ℝ → ℝ} (hθ : ContinuousAt θ α)
    {f : ℝ → ℝ → ℝ} {M : ℝ}
    (hm : ∀ β, Measurable (f β)) (hf : ∀ x, ContinuousAt (fun β => f β x) α)
    (hF : ∀ᶠ β in 𝓝 α, ∀ x, |f β x| ≤ M * exp (-|x|)) :
    ContinuousAt (fun β => singleIntegral (f β) (θ β)) α := by
  unfold singleIntegral
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => M * weightedSingle x) ?_ ?_ (weightedSingle_integrable.restrict.const_mul _) ?_
  · refine Eventually.of_forall fun β => ((hm β).mul ?_).aestronglyMeasurable
    unfold detX
    fun_prop
  · filter_upwards [hF] with β hb
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs,abs_mul,weightedSingle]
    exact (mul_le_mul (hb x) (logDetX_bound hx (θ β)) (abs_nonneg _)
      ((abs_nonneg _).trans (hb x))).trans_eq (by ring)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h := logPair_continuousAt (show 0 < x from hx).le le_rfl (show 0 < x from hx).ne'
      hθ (continuousAt_const (y:=0))
    simp only [logPair,show detX 0 0 = 0 by simp [detX],sub_zero] at h
    exact ((hf x).mul h).tendsto

theorem rowDensity_uniform (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ M : ℝ, ∀ᶠ β in 𝓝 α, ∀ n x, |(state β n).rowDensity β x| ≤ M * exp (-|x|) := by
  obtain ⟨R,hR,h1,h2⟩ := compact_interval hα
  have hp : R ∈ Ico (0:ℝ) 1 := ⟨(hα.1.trans h2).le,hR⟩
  refine ⟨2*densityBound R,?_⟩
  filter_upwards [Ioo_mem_nhds hα.1 hα.2,Ioo_mem_nhds h1 h2] with β hβ hb n x
  have hd := densityBound_pos hp
  rw [abs_of_nonneg (((state β n).row_data (state_active hβ n)).2.1 x),mul_assoc]
  exact (rowDensity_bound hβ hp (by linarith [hb.1]) hb.2.le n x).trans
    (mul_le_mul_of_nonneg_right (rowIntegral_le_two hβ n) (by positivity))

end XXZ.Step70.Angles
