import Zero
import Mathlib.Order.Hom.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Annals 745498f1, thermal/03_gibbs.tex:47. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace XXZ.AnnalsGibbs.Original
variable {n : ℕ}

private def reorder (e : Equiv.Perm (Fin n)) (t : Fin n → ℝ) : Fin n → ℝ :=
  t ∘ e

private theorem reorder_preserving (e : Equiv.Perm (Fin n)) :
    MeasurePreserving (reorder e) volume volume := by
  have he : reorder e = ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e.symm) := by
    funext t i
    rw [MeasurableEquiv.coe_piCongrLeft]
    exact (show (Equiv.piCongrLeft (fun _ : Fin n => ℝ) e.symm) t i = t (e i) by
      simpa using Equiv.piCongrLeft_apply_apply (fun _ : Fin n => ℝ) e.symm t (e i)).symm
  rw [he]
  exact volume_measurePreserving_piCongrLeft _ _

private theorem disjoint_orders (σ : Fin n → Bool) :
    Pairwise (Function.onFun Disjoint
      (fun e : Equiv.Perm (Fin n) => reorder e ⁻¹' simplex σ)) := by
  intro e f hef
  apply Set.disjoint_left.mpr
  intro t he hf
  have hm : StrictMono (t ∘ e) := he.1
  have hn : StrictMono (t ∘ f) := hf.1
  have H := hm.eq_of_range_eq hn (by rw [e.surjective.range_comp, f.surjective.range_comp])
  have hi : Function.Injective t := by
    intro x y hxy
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,rfl⟩ := e.surjective y
    exact congrArg e (hm.injective hxy)
  exact hef (Equiv.ext fun i => hi (congrFun H i))

theorem simplex_bound (σ : Fin n → Bool) :
    volume (simplex σ) ≤ 1 / (n.factorial : ℝ≥0∞) := by
  have hsub : (⋃ e : Equiv.Perm (Fin n), reorder e ⁻¹' simplex σ) ⊆
      Icc (0 : Fin n → ℝ) 1 := by
    intro t ht
    obtain ⟨e,he⟩ := Set.mem_iUnion.mp ht
    have h (i : Fin n) : t i ∈ Ioo (0:ℝ) 1 := by
      obtain ⟨j,rfl⟩ := e.surjective i
      exact he.2.1 j
    exact ⟨fun i => (h i).1.le,fun i => (h i).2.le⟩
  have h := measure_mono (μ := volume) hsub
  rw [measure_iUnion (disjoint_orders σ)
    (fun e => (reorder_preserving e).measurable (measurable_simplex σ)),
    Real.volume_Icc_pi] at h
  have aux (e : Equiv.Perm (Fin n)) :
      volume (reorder e ⁻¹' simplex σ) = volume (simplex σ) :=
    (reorder_preserving e).measure_preimage (measurable_simplex σ).nullMeasurableSet
  apply (ENNReal.le_div_iff_mul_le (Or.inr one_ne_zero) (Or.inl (by finiteness))).2
  rw [mul_comm]
  simpa [aux,tsum_fintype,Fintype.card_perm] using h

theorem length_measurable : Measurable (fun B : Record => B.events.length) :=
  measurable_fst.comp (comap_measurable recordCode)

def weight (R : ℝ≥0∞) (B : Record) := R ^ B.events.length

theorem weight_measurable (R : ℝ≥0∞) : Measurable (weight R) :=
  (measurable_of_countable (fun k : ℕ => R ^ k)).comp length_measurable

theorem block_integral (R : ℝ≥0∞) (σ : Fin n → Bool) :
    (∫⁻ D, weight R D ∂((volume.comap (Subtype.val : simplex σ → Fin n → ℝ)).map
      (fromTimes σ))) = R ^ n * volume (simplex σ) := by
  rw [lintegral_map (weight_measurable _) (measurable_times _)]
  simp only [weight, fromTimes, List.length_ofFn,lintegral_const,
    (MeasurableEmbedding.subtype_coe (measurable_simplex σ)).comap_apply,
    Set.image_univ,Subtype.range_coe]

set_option maxHeartbeats 1200000 in
theorem bond_moment {R : ℝ} (hR : 0 ≤ R) :
    (∫⁻ D, weight (ENNReal.ofReal R) D ∂pathMeasure) ≤
      ENNReal.ofReal (Real.exp (2*R)) := by
  have hseries : ENNReal.ofReal (Real.exp (2*R)) =
      1 + ∑' k : ℕ, ENNReal.ofReal ((2*R)^(k+1) / ((k+1).factorial : ℝ)) := by
    have e := (NormedSpace.expSeries_div_summable (2*R))
    have hs : Real.exp (2*R) = ∑' n : ℕ, (2*R)^n / (n.factorial : ℝ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have e2 : Summable (fun k : ℕ => (2*R)^(k+1) / ((k+1).factorial : ℝ)) := e.comp_injective Nat.succ_injective
    rw [hs, e.tsum_eq_zero_add,
      ENNReal.ofReal_add (by positivity) (by exact tsum_nonneg fun _ => by positivity),
      ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) e2]
    simp
  rw [pathMeasure, lintegral_add_measure, lintegral_dirac, lintegral_sum_measure, hseries]
  apply add_le_add
  · simp [weight,empty]
  · apply tsum_le_tsum
    intro k
    dsimp only
    rw [lintegral_sum_measure,tsum_fintype]
    simp_rw [block_integral]
    refine le_trans (Finset.sum_le_sum (fun i _ =>
      mul_le_mul_right (simplex_bound i) ((ENNReal.ofReal R)^(k+1)))) ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity)]
    push_cast
    simp [mul_pow,div_eq_mul_inv,mul_assoc]

instance pathFinite : IsFiniteMeasure pathMeasure where
  measure_univ_lt_top := by
    have h := bond_moment (R := 1) (by norm_num)
    simp [weight] at h
    exact lt_of_le_of_lt h ENNReal.ofReal_lt_top

theorem weight_memLp (b : ℂ) :
    MemLp (fun B : Record => b ^ B.events.length) 2 pathMeasure := by
  have hm : Measurable (fun B : Record => b ^ B.events.length) :=
    (measurable_of_countable (fun k : ℕ => b ^ k)).comp length_measurable
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  refine ⟨(hm.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  have h := (bond_moment (R := ‖b‖ ^ 2) (by positivity)).trans_lt ENNReal.ofReal_lt_top
  rw [hasFiniteIntegral_def]
  simpa [weight, Real.eNorm_eq_ofReal, norm_pow, ENNReal.ofReal_pow,
    pow_right_comm] using h

end XXZ.AnnalsGibbs.Original
