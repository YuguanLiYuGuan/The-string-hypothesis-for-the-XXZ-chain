import Moments
import Shuffle

/-! thermal/03_gibbs.tex:138–142. Inside an insertion a bond can carry
nonzero net current. As in Zero and Moments, each record has strictly
ordered times with Lebesgue measure and a list of signs with counting
measure. Without the condition on the net current, the moment is exact. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace XXZ.AnnalsGibbs.Original

structure UnrestrictedRecord where
  events : Events
  increasing : events.Pairwise (fun x y => x.1 < y.1)
  times : ∀ e ∈ events, e.1 ∈ Set.Ioo (0:ℝ) 1

namespace UnrestrictedRecord
variable {n : ℕ}

def code (B : UnrestrictedRecord) : ℕ × (ℕ → ℝ × Bool) :=
  (B.events.length, fun i => B.events[i]?.getD (0,false))

instance : MeasurableSpace UnrestrictedRecord :=
  MeasurableSpace.comap code inferInstance

theorem code_injective : Function.Injective code := by
  intro B D h
  have he : B.events = D.events := by
    apply List.ext_getElem (congrArg Prod.fst h)
    intro i hi hj
    have hh := congrFun (congrArg Prod.snd h) i
    simpa [code, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using hh
  cases B
  cases D
  simp_all

instance : MeasurableSingletonClass UnrestrictedRecord where
  measurableSet_singleton B := by
    refine ⟨{code B}, measurableSet_singleton _, ?_⟩
    ext D
    simp only [Set.mem_preimage, Set.mem_singleton_iff, code_injective.eq_iff]

def ofBalanced (B : Record) : UnrestrictedRecord := ⟨B.events, B.increasing, B.times⟩

theorem measurable_ofBalanced : Measurable ofBalanced :=
  measurable_comap_iff.mpr (comap_measurable recordCode)

abbrev region (n : ℕ) := EventTimes.ordered (n := n) (· < ·)

/-- All n! orders occur when the relation in the shuffle formula is empty. -/
theorem region_volume (n : ℕ) :
    volume (region n) = 1 / (n.factorial : ℝ≥0∞) := by
  have cube : EventTimes.ordered (n := n) (fun _ _ => False) =
      univ.pi (fun _ : Fin n => Ioo (0:ℝ) 1) := by
    ext t
    simp [EventTimes.ordered, Set.mem_pi]
  have h := EventTimes.shuffle (n := n) (fun _ _ => False) (fun _ => 1)
  rw [cube] at h
  have hv : 1 = (n.factorial : ℝ≥0∞) * volume (region n) := by
    simpa [EventTimes.preserves, lintegral_const, volume_pi_pi, Real.volume_Ioo,
      Fintype.card_perm, nsmul_eq_mul, region] using h
  have hn : (n.factorial:ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  apply le_antisymm
  · apply (ENNReal.le_div_iff_mul_le (Or.inr one_ne_zero) (Or.inl (by finiteness))).2
    rw [mul_comm, ← hv]
  · rw [ENNReal.div_le_iff hn (by finiteness)]
    simpa only [mul_comm] using hv.le

def fromOrdered (σ : Fin n → Bool) (t : region n) : UnrestrictedRecord where
  events := List.ofFn (fun i => (t.val i, σ i))
  increasing := List.pairwise_ofFn.mpr (fun _ _ hij => t.property.2 _ _ hij)
  times := List.forall_mem_ofFn_iff.mpr t.property.1

theorem measurable_ordered (σ : Fin n → Bool) : Measurable (fromOrdered σ) := by
  apply measurable_comap_iff.mpr
  apply Measurable.prodMk
  · simp [fromOrdered]
  · apply Measurable.of_eval
    intro i
    by_cases hi : i < n
    · have he (t : region n) :
          (code (fromOrdered σ t)).2 i = (t.val ⟨i,hi⟩, σ ⟨i,hi⟩) := by
        simp [code,fromOrdered,hi]
      change Measurable (fun t : region n => (code (fromOrdered σ t)).2 i)
      simp only [he]
      exact ((measurable_pi_apply _).comp measurable_subtype_coe).prodMk measurable_const
    · have he (t : region n) : (code (fromOrdered σ t)).2 i = (0,false) := by
        simp [code,fromOrdered,hi]
      change Measurable (fun t : region n => (code (fromOrdered σ t)).2 i)
      simp only [he]
      exact measurable_const

/-- The term n = 0 is the empty record with mass one. -/
def law : Measure UnrestrictedRecord :=
  Measure.sum fun n : ℕ => Measure.sum fun σ : Fin n → Bool =>
    (volume.comap (Subtype.val : region n → Fin n → ℝ)).map (fromOrdered σ)

def weight (R : ℝ≥0∞) (B : UnrestrictedRecord) := R ^ B.events.length

theorem weight_measurable (R : ℝ≥0∞) : Measurable (weight R) :=
  (measurable_of_countable (fun k : ℕ => R ^ k)).comp
    (measurable_fst.comp (comap_measurable code))

theorem sign_moment (R : ℝ≥0∞) (σ : Fin n → Bool) :
    (∫⁻ D, weight R D ∂((volume.comap (Subtype.val : region n → Fin n → ℝ)).map
      (fromOrdered σ))) = R ^ n * (1 / (n.factorial : ℝ≥0∞)) := by
  rw [lintegral_map (weight_measurable _) (measurable_ordered _)]
  simp only [weight, fromOrdered, List.length_ofFn, lintegral_const,
    (MeasurableEmbedding.subtype_coe (EventTimes.measurable_ordered (n:=n) (· < ·))).comap_apply,
    Set.image_univ, Subtype.range_coe, region_volume]

theorem moment {R : ℝ} (hR : 0 ≤ R) :
    (∫⁻ D, weight (ENNReal.ofReal R) D ∂law) = ENNReal.ofReal (Real.exp (2*R)) := by
  have hs : Real.exp (2*R) = ∑' n : ℕ, (2*R)^n / (n.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [law, lintegral_sum_measure, hs,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (NormedSpace.expSeries_div_summable (2*R))]
  refine tsum_congr fun n => ?_
  rw [lintegral_sum_measure, tsum_fintype]
  simp_rw [sign_moment]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity)]
  push_cast
  simp [mul_pow, div_eq_mul_inv, mul_assoc]

instance : IsFiniteMeasure law where
  measure_univ_lt_top := by
    have h := moment (R := 1) (by norm_num)
    simp [weight] at h
    exact lt_of_eq_of_lt h ENNReal.ofReal_lt_top

theorem weight_memLp (b : ℂ) :
    MemLp (fun B : UnrestrictedRecord => b ^ B.events.length) 2 law := by
  have hm : Measurable (fun B : UnrestrictedRecord => b ^ B.events.length) :=
    (measurable_of_countable (fun k : ℕ => b ^ k)).comp
      (measurable_fst.comp (comap_measurable code))
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  refine ⟨(hm.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  have h := (moment (R := ‖b‖ ^ 2) (by positivity)).trans_lt ENNReal.ofReal_lt_top
  rw [hasFiniteIntegral_def]
  simpa [weight, Real.eNorm_eq_ofReal, norm_pow, ENNReal.ofReal_pow, pow_right_comm] using h

#print axioms region_volume
#print axioms moment
#print axioms weight_memLp
end UnrestrictedRecord
end XXZ.AnnalsGibbs.Original
