import XXZ.Paper93BPositive
import XXZ.ArithmeticWeak
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! 93B, (lim-disc). Ordered pairs of complex nodes with masses 1/n.
No lower bound on their number is needed. After truncation the diagonal
contributes exactly -j times the number of nodes, before division by n². -/
noncomputable section
open Real Set MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace XXZ.Paper93B.Disc

private theorem prod_normalized (μ : FiniteMeasure ℂ) :
    μ.prod μ = (μ.mass * μ.mass) • (μ.normalize.prod μ.normalize).toFiniteMeasure := by
  let c := μ.mass
  let ν := μ.normalize
  have hm : μ = c • ν.toFiniteMeasure := μ.self_eq_mass_smul_normalize
  change μ.prod μ = (c*c) • (ν.prod ν).toFiniteMeasure
  rw [hm]
  apply FiniteMeasure.toMeasure_injective
  simp only [FiniteMeasure.toMeasure_prod,FiniteMeasure.toMeasure_smul,
    Measure.prod_smul_left,Measure.prod_smul_right,smul_smul]
  rfl

/-- Product convergence for finite measures, including a zero limit. -/
theorem product {μ : ℕ → FiniteMeasure ℂ} {ν : FiniteMeasure ℂ}
    (h : Tendsto μ atTop (𝓝 ν)) :
    Tendsto (fun i => (μ i).prod (μ i)) atTop (𝓝 (ν.prod ν)) := by
  by_cases h₀ : ν = 0
  · subst ν
    rw [FiniteMeasure.zero_prod]
    apply FiniteMeasure.tendsto_zero_of_tendsto_zero_mass
    simpa only [FiniteMeasure.mass_prod,FiniteMeasure.zero_mass,zero_mul] using h.mass.mul h.mass
  have hn := FiniteMeasure.tendsto_normalize_of_tendsto h h₀
  have ht := ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp
    (ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hn.prodMk_nhds hn))
  simp only [prod_normalized]
  exact (h.mass.mul h.mass).smul ht

variable {ι : Type*}

def empirical (n : ℕ) (I : Finset ι) (z : ι → ℂ) : FiniteMeasure ℂ :=
  ⟨Real.toNNReal (1/(n:ℝ)) • ∑ i ∈ I, Measure.dirac (z i), by infer_instance⟩

theorem empirical_integral (n : ℕ) (I : Finset ι) (z : ι → ℂ) (f : ℂ → ℝ) :
    (∫ x, f x ∂(empirical n I z : Measure ℂ)) = (∑ i ∈ I, f (z i))/n := by
  change (∫ x, f x ∂(Real.toNNReal (1/(n:ℝ)) • ∑ i ∈ I, Measure.dirac (z i))) = _
  rw [integral_smul_nnreal_measure,integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp)),
    NNReal.smul_def,smul_eq_mul,Real.coe_toNNReal _ (by positivity : (0:ℝ) ≤ 1/(n:ℝ))]
  simp only [integral_dirac,div_eq_mul_inv,mul_comm,mul_one]

theorem empirical_pair (n : ℕ) (I : Finset ι) (z : ι → ℂ) (K : ℂ × ℂ →ᵇ ℝ) :
    (∫ x, K x ∂((empirical n I z).prod (empirical n I z) : Measure (ℂ × ℂ))) =
      (∑ i ∈ I, ∑ k ∈ I, K (z i,z k))/(n:ℝ)^2 := by
  rw [FiniteMeasure.toMeasure_prod,integral_prod K (K.integrable _),empirical_integral]
  simp only [empirical_integral,← sum_div]
  ring

def cut (j : ℕ) : ℂ × ℂ →ᵇ ℝ :=
  Arithmetic.cutLog (fun x => ‖x.1-x.2‖) (by fun_prop)
    (exp_pos (-(j:ℝ))) (exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) j] : -(j:ℝ) ≤ j))

theorem cut_value (j : ℕ) (x y : ℂ) :
    cut j (x,y) = log (max (exp (-j:ℝ)) (min (exp j) ‖x-y‖)) := rfl

theorem cut_diag (j : ℕ) (x : ℂ) : cut j (x,x) = -(j:ℝ) := by
  rw [cut_value,sub_self,norm_zero,min_eq_right (exp_pos _).le,max_eq_left (exp_pos _).le,log_exp]

variable [DecidableEq ι]

def pairs (I : Finset ι) (z : ι → ℂ) (f : ℂ × ℂ → ℝ) :=
  ∑ i ∈ I, ∑ k ∈ I.erase i, f (z i,z k)

def logDistance (x : ℂ × ℂ) := log ‖x.1 - x.2‖

theorem offdiag (I : Finset ι) (z : ι → ℂ) (f : ℂ × ℂ → ℝ) :
    pairs I z f = ∑ q ∈ I.offDiag, f (z q.1,z q.2) := by
  have he : I.offDiag = (I ×ˢ I).filter fun p => p.1 ≠ p.2 := by
    ext p
    simp [and_assoc]
  rw [he,sum_filter,sum_product,pairs]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,filter_ne]

theorem cut_pairs (n j : ℕ) (I : Finset ι) (z : ι → ℂ) :
    pairs I z (cut j)/(n:ℝ)^2 =
      (∫ x, cut j x ∂((empirical n I z).prod (empirical n I z) : Measure (ℂ × ℂ))) +
        (I.card:ℝ)*j/(n:ℝ)^2 := by
  rw [empirical_pair,← add_div]
  congr 1
  have he (i : ι) (hi : i ∈ I) :
      ∑ k ∈ I.erase i, cut j (z i,z k) = (∑ k ∈ I, cut j (z i,z k)) + j := by
    have h := sum_erase_add _ (fun k => cut j (z i,z k)) hi
    rw [cut_diag] at h
    linarith
  rw [pairs,sum_congr rfl he,sum_add_distrib,sum_const,nsmul_eq_mul]

variable {ν : FiniteMeasure ℝ}
open Step70.Angles

theorem push_diagonal {p s : ℕ} (hs : 0 < s) (ξ : ℝ → ℝ) :
    ∀ᵐ z ∂(Mixed.push p s ξ).prod (Mixed.push p s ξ), z.1 ≠ z.2 := by
  have hm : Measurable (centerImage p s) := by unfold centerImage; fun_prop
  let μ := positiveAxis.withDensity (fun x => ENNReal.ofReal (ξ x))
  have ha : μ ≪ positiveAxis := withDensity_absolutelyContinuous _ _
  rw [Mixed.push, Measure.map_prod_map _ _ hm hm]
  refine (ae_map_iff (hm.prodMap hm).aemeasurable (by measurability)).mpr ?_
  have hu : ∀ᵐ z ∂μ.prod μ, 0 < z.1 ∧ 0 < z.2 ∧ z.1 ≠ z.2 :=
    (ha.prod ha).ae_le positivePair_ae
  filter_upwards [hu] with z hz
  change centerImage p s z.1 ≠ centerImage p s z.2
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  apply sub_ne_zero.mp
  apply abs_pos.mp
  rw [centerImage_dist]
  have h := norm_pos_iff.mpr (detX_ne (mul_pos hs' hz.1).le (mul_pos hs' hz.2.1).le
    (fun he => hz.2.2 (mul_left_cancel₀ hs'.ne' he)) 0 0)
  positivity

def target (ν : FiniteMeasure ℝ) (j : ℕ) :=
  ∫ x : ℝ × ℝ, cut j ((x.1:ℂ),(x.2:ℂ)) ∂(ν.prod ν : Measure (ℝ × ℝ))

theorem remove (hi : Integrable (fun z : ℝ × ℝ => log |z.1-z.2|) (ν.prod ν : Measure (ℝ × ℝ)))
    (hd : ∀ᵐ z ∂(ν.prod ν : Measure (ℝ × ℝ)), z.1 ≠ z.2) :
    Tendsto (target ν) atTop (𝓝 (Mixed.logarithmicEnergy ν)) := by
  unfold target Mixed.logarithmicEnergy
  refine tendsto_integral_of_dominated_convergence (fun z => |log (|z.1-z.2|)|)
    (fun j => ((cut j).continuous.comp (by fun_prop)).aestronglyMeasurable) hi.abs ?_ ?_
  · intro j
    filter_upwards [hd] with z hz
    rw [Real.norm_eq_abs,cut_value,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have h : 0 < |z.1-z.2| := abs_pos.mpr (sub_ne_zero.mpr hz)
    have h₀ : (0:ℝ) ≤ j := Nat.cast_nonneg j
    rcases le_total (exp j) |z.1-z.2| with hu|hu
    · rw [min_eq_left hu,max_eq_right (exp_le_exp.mpr (by linarith : -(j:ℝ) ≤ j)),log_exp,
        abs_of_nonneg h₀]
      have h' := log_le_log (exp_pos _) hu
      rw [log_exp] at h'
      exact h'.trans (le_abs_self _)
    rw [min_eq_right hu]
    rcases le_total (exp (-j:ℝ)) |z.1-z.2| with hl|hl
    · rw [max_eq_right hl]
    rw [max_eq_left hl,log_exp,abs_neg,abs_of_nonneg h₀]
    have h' := log_le_log h hl
    rw [log_exp] at h'
    exact (by linarith : (j:ℝ) ≤ -log |z.1-z.2|).trans (neg_le_abs _)
  filter_upwards [hd] with z hz
  have h : 0 < |z.1-z.2| := abs_pos.mpr (sub_ne_zero.mpr hz)
  have ht : Tendsto (fun j : ℕ => exp (-j:ℝ)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ht.eventually_lt_const h,
    (tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop |z.1-z.2|)]
    with j hj hu
  change |z.1-z.2| ≤ exp j at hu
  rw [cut_value,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,min_eq_right hu,
    max_eq_right hj.le]

variable {A : ℕ → Type*} [∀ r, DecidableEq (A r)] {n : ℕ → ℕ}
    {I : ∀ r, Finset (A r)} {z : ∀ r, A r → ℂ}

theorem cut_limit (h : Tendsto (fun r => empirical (n r) (I r) (z r)) atTop
      (𝓝 (ν.map Complex.ofReal)))
    (hn : Tendsto n atTop atTop)
    (hc : ∀ᶠ r in atTop, (I r).card ≤ n r) (j : ℕ) :
    Tendsto (fun r => pairs (I r) (z r) (cut j)/(n r:ℝ)^2) atTop (𝓝 (target ν j)) := by
  have hb := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (product h) (cut j)
  rw [FiniteMeasure.map_prod_map _ _ Complex.measurable_ofReal Complex.measurable_ofReal,
    FiniteMeasure.toMeasure_map,integral_map
      (Complex.measurable_ofReal.prodMap Complex.measurable_ofReal).aemeasurable
      (cut j).continuous.aestronglyMeasurable] at hb
  have hd : Tendsto (fun r => ((I r).card:ℝ)*j/(n r:ℝ)^2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun r => by positivity) ?_
      ((tendsto_const_nhds (x:=(j:ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp hn))
    filter_upwards [hc] with r hr
    change _ ≤ (j:ℝ)/n r
    have ht : ((I r).card:ℝ) ≤ n r := by exact_mod_cast hr
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg j))
      (sq_nonneg (n r:ℝ))).trans ?_
    by_cases hz : n r = 0
    · simp [hz]
    have hp : 0 < (n r:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
    field_simp
    exact le_rfl
  simp only [cut_pairs]
  simpa only [target,FiniteMeasure.toMeasure_prod,Prod.map,add_zero] using hb.add hd

/-- The untruncated ordered sum is the expression on the right of (lim-disc).
The hypothesis about tails is used only after taking the size limit at a fixed cutoff. -/
theorem limit (h : Tendsto (fun r => empirical (n r) (I r) (z r)) atTop
      (𝓝 (ν.map Complex.ofReal)))
    (hn : Tendsto n atTop atTop)
    (hc : ∀ᶠ r in atTop, (I r).card ≤ n r)
    (hi : Integrable (fun z : ℝ × ℝ => log |z.1-z.2|) (ν.prod ν : Measure (ℝ × ℝ)))
    (hd : ∀ᵐ z ∂(ν.prod ν : Measure (ℝ × ℝ)), z.1 ≠ z.2)
    (ht : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ r in atTop,
      |pairs (I r) (z r) logDistance - pairs (I r) (z r) (cut j)|/(n r:ℝ)^2 ≤ ε) :
    Tendsto (fun r => pairs (I r) (z r) logDistance/(n r:ℝ)^2)
      atTop (𝓝 (Mixed.logarithmicEnergy ν)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₀ := show 0 < ε/4 by positivity
  obtain ⟨j,hj,he⟩ := ((ht _ h₀).and (Metric.tendsto_nhds.mp (remove hi hd) _ h₀)).exists
  filter_upwards [hj,Metric.tendsto_nhds.mp (cut_limit h hn hc j) _ h₀] with r hr hr'
  rw [Real.dist_eq] at he hr' ⊢
  rw [← abs_of_nonneg (sq_nonneg (n r:ℝ)),← abs_div,sub_div] at hr
  exact lt_of_le_of_lt ((abs_sub_le _ _ _).trans (add_le_add hr
    ((abs_sub_le _ _ _).trans (add_le_add hr'.le he.le)))) (by linarith)

#print axioms XXZ.Paper93B.Disc.limit
#print axioms XXZ.Paper93B.Disc.push_diagonal
end XXZ.Paper93B.Disc
