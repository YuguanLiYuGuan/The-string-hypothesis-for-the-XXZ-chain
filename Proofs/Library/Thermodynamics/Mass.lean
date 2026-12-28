import XXZ.PhaseFourSupport
import XXZ.PhaseThreeNearTight
import XXZ.PhaseThreeGeometry

/-! Step 70, theorem 2. Uniformity in the centre follows by extracting
the centre and the measure on the same subsequence. -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal
namespace XXZ.Step70
open Arithmetic

def Segment (μ : Measure ℂ) : Prop :=
  ∀ x ∈ Icc (-1:ℝ) 1, (x:ℂ) ∈ μ.support

theorem uniform_mass (hs : ∀ j : ℕ → ℕ, Tendsto j atTop atTop →
    ∀ μ : ProbabilityMeasure ℂ, Tendsto (jointLaw ∘ j) atTop (𝓝 μ) → Segment μ)
    {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, ∀ x ∈ Icc (-1:ℝ) 1,
      c ≤ (jointLaw k : Measure ℂ).real (ball (x:ℂ) r) := by
  by_contra hn
  have bad (i : ℕ) : ∃ k, i ≤ k ∧ ∃ x ∈ Icc (-1:ℝ) 1,
      (jointLaw k : Measure ℂ).real (ball (x:ℂ) r) < 1/((i:ℝ)+1) := by
    by_contra! hne
    exact hn ⟨1/((i:ℝ)+1),by positivity,eventually_atTop.mpr ⟨i,hne⟩⟩
  choose j hj x hx hb using bad
  have ht : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  obtain ⟨a,ha,φ,hφ,hx'⟩ := isCompact_Icc.tendsto_subseq hx
  obtain ⟨μ,ψ,hψ,hw⟩ := Near.jointLaw_subsequence (j ∘ φ)
  have hq := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hsup := hs _ (ht.comp hq) μ hw a ha
  have hp := (Measure.mem_support_iff_forall _).mp hsup _ (ball_mem_nhds _ (half_pos hr))
  have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw
    (isOpen_ball (x:=(a:ℂ)) (ε:=r/2))
  have he : ∀ᶠ i in atTop, ((jointLaw ∘ (j ∘ φ) ∘ ψ) i : Measure ℂ) (ball (a:ℂ) (r/2)) ≤
      ENNReal.ofReal (1/((φ (ψ i):ℝ)+1)) := by
    filter_upwards [(hx'.comp hψ.tendsto_atTop).eventually (ball_mem_nhds a (half_pos hr))] with i hi
    refine (measure_mono ?_).trans (show (jointLaw (j (φ (ψ i))) : Measure ℂ)
      (ball (x (φ (ψ i)):ℂ) r) ≤ _ from ?_)
    · intro z hz
      have hh : dist (x (φ (ψ i)):ℂ) (a:ℂ) < r/2 := by
        simpa only [Function.comp_apply,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real]
          using hi
      rw [mem_ball] at hz ⊢
      linarith [dist_triangle z (a:ℂ) (x (φ (ψ i)):ℂ),dist_comm (a:ℂ) (x (φ (ψ i)):ℂ)]
    · rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hb _).le
  have hz := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_one_div_add_atTop_nhds_zero_nat.comp hq)
  have he' := hl.trans ((liminf_le_liminf he).trans_eq hz.liminf_eq)
  rw [ENNReal.ofReal_zero] at he'
  exact hp.not_ge he'

def localOrder (n : ℕ) (x r : ℝ) :=
  (rootSum (polyC (xxzPoly n)).roots).real (ball (x:ℂ) r)

theorem localOrder_eq (k : ℕ) (x r : ℝ) :
    localOrder (k+2) x r = (Step37.M (k+2) : ℝ) *
      (jointLaw k : Measure ℂ).real (ball (x:ℂ) r) := by
  have hp := xxzPoly_pos (show 2 ≤ k+2 by omega)
  rw [←xxzPoly_degree]
  let P := xxzPoly (k+2)
  let μ := rootSum (polyC P).roots
  change (μ (ball (x:ℂ) r)).toReal = (P.natDegree:ℝ) *
    ((((P.natDegree:ℝ≥0∞)⁻¹ • μ) (ball (x:ℂ) r))).toReal
  rw [smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  rw [←mul_assoc,mul_inv_cancel₀ (by exact_mod_cast hp.ne'),one_mul]

theorem uniform_orders (hs : ∀ j : ℕ → ℕ, Tendsto j atTop atTop →
    ∀ μ : ProbabilityMeasure ℂ, Tendsto (jointLaw ∘ j) atTop (𝓝 μ) → Segment μ)
    {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ x ∈ Icc (-1:ℝ) 1,
      c * (Step33.dimR n * (n:ℝ)^2) ≤ localOrder n x r := by
  obtain ⟨c,hc,h⟩ := uniform_mass hs hr
  obtain ⟨i,hi⟩ := eventually_atTop.mp h
  refine ⟨c/8,by positivity,eventually_atTop.mpr ⟨i+2,?_⟩⟩
  intro n hn x hx
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  rw [localOrder_eq]
  have he := Near.W_le_degree (k+2) (by omega)
  rw [xxzPoly_degree] at he
  unfold Near.W at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hi k (by omega) x hx) (by positivity))
  nlinarith [mul_le_mul_of_nonneg_left he hc.le]

end XXZ.Step70

