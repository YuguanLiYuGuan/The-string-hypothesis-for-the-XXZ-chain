import XXZ.PhaseFourGAngleLineMeasure
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries

/-! Convergence of angular Fourier coefficients from a.e. convergence
and a uniform square-summable majorant. -/
noncomputable section
open Real MeasureTheory AddCircle Filter Set
open scoped Topology
namespace XXZ.Step70.Harmonic
open Angles
local instance periodF : Fact (0 < 2*π) := ⟨Real.two_pi_pos⟩

def Bdd (b : ℝ) (f : CircleAngle → ℂ) :=
  Continuous f ∧ ∀ i : ℤ, ‖fourierCoeff f i‖ ≤ b / |(i:ℝ)|

def bound (b : ℝ) := ∑' i : ℤ, b^2*(1 / (i:ℝ)^2)

variable {b : ℝ} {f : CircleAngle → ℂ}
lemma Bdd.sq (h : Bdd b f) :
    (∫ t, ‖f t‖ ^ 2 ∂haarAddCircle) ≤ bound b := by
  let g : C(CircleAngle,ℂ) := ⟨f,h.1⟩
  have hp := hasSum_sq_fourierCoeff (ContinuousMap.toLp 2 haarAddCircle ℂ g)
  simp_rw [fourierCoeff_toLp] at hp
  have he : (∫ t, ‖f t‖ ^ 2 ∂haarAddCircle) =
      ∫ t, ‖(ContinuousMap.toLp 2 haarAddCircle ℂ g) t‖^2 ∂haarAddCircle := by
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toAEEqFun haarAddCircle g] with t ht
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) ht.symm
  rw [he,←hp.tsum_eq]
  refine Summable.tsum_le_tsum (fun i => ?_) hp.summable
    ((Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)).mul_left (b^2))
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (h.2 i) 2) ?_
  rw [div_pow,sq_abs,mul_one_div]

lemma Bdd.sub {c : ℝ} {g : CircleAngle → ℂ} (h : Bdd b f) (hg : Bdd c g) :
    Bdd (b+c) (f-g) := by
  refine ⟨h.1.sub hg.1,fun i => ?_⟩
  have he : fourierCoeff (f-g) i = fourierCoeff f i - fourierCoeff g i := by
    simp only [fourierCoeff,Pi.sub_apply,smul_sub]
    exact integral_sub ((h.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).fourier_smul _)
      ((hg.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).fourier_smul _)
  rw [he,add_div]
  exact (norm_sub_le _ _).trans (add_le_add (h.2 _) (hg.2 _))

theorem tends {F : ℕ → CircleAngle → ℂ} (h : ∀ n, Bdd b (F n))
    (hf : ∀ᵐ t ∂(haarAddCircle : Measure CircleAngle), Tendsto (fun n => F n t) atTop (𝓝 0))
    (m : ℤ) : Tendsto (fun n => fourierCoeff (F n) m) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_order.mpr ⟨fun ε he => Eventually.of_forall fun n =>
    he.trans_le (norm_nonneg _),?_⟩
  intro ε he
  obtain ⟨K,hK,hb⟩ : ∃ K : ℝ, 0 < K ∧ bound b/K < ε/2 := by
    obtain ⟨K,hK⟩ := exists_gt (max (0:ℝ) (bound b/(ε/2)))
    obtain ⟨hk,hi⟩ := max_lt_iff.mp hK
    exact ⟨K,hk,(div_lt_iff₀ hk).mpr (by rw [mul_comm]; exact (div_lt_iff₀ (half_pos he)).mp hi)⟩
  let w (n : ℕ) t := min ‖F n t‖ K
  have hw (n) : Continuous (w n) := (h n).1.norm.min continuous_const
  have hl : Tendsto (fun n => ∫ t, w n t ∂haarAddCircle) atTop
      (𝓝 (∫ _ : CircleAngle, (0:ℝ) ∂haarAddCircle)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => K)
      (fun n => (hw n).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · exact fun n => ae_of_all _ fun t => by
        rw [Real.norm_of_nonneg (show 0 ≤ w n t from le_min (norm_nonneg _) hK.le)]
        exact min_le_right _ _
    filter_upwards [hf] with t ht
    simpa [min_eq_left hK.le] using ht.norm.min (tendsto_const_nhds (x:=K))
  rw [integral_zero] at hl
  filter_upwards [hl.eventually (gt_mem_nhds (half_pos he))] with n hn
  apply lt_of_le_of_lt (norm_integral_le_integral_norm _)
  simp only [norm_smul,fourier_apply,Circle.norm_coe,one_mul]
  have hc : ∀ u : CircleAngle → ℝ, Continuous u → Integrable u haarAddCircle :=
    fun _ hu => hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu : Continuous (fun t => ‖F n t‖^2) := (h n).1.norm.pow 2
  apply lt_of_le_of_lt (integral_mono (hc _ (h n).1.norm)
    ((hc _ (hw n)).add ((hc _ hu).div_const K)) ?_)
  · simp only [Pi.add_apply]
    rw [integral_add (hc _ (hw n)) ((hc _ hu).div_const K),integral_div]
    have hv := (div_le_div_of_nonneg_right (h n).sq hK.le).trans_lt hb
    change (∫ t, w n t ∂haarAddCircle) < ε/2 at hn
    linarith
  intro t
  change ‖F n t‖ ≤ min ‖F n t‖ K+‖F n t‖^2/K
  rcases le_total ‖F n t‖ K with ht|ht
  · rw [min_eq_left ht]; exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right ht]
    apply le_trans _ (le_add_of_nonneg_left hK.le)
    exact (le_div_iff₀ hK).mpr (by nlinarith [norm_nonneg (F n t)])

end XXZ.Step70.Harmonic
end
