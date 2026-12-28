import Original56.StripA

/-!
Summation of the line measures upwards in steps of two and reflection (10_axisroots.tex:168-175).

m is a finite measure on X × ℝ, invariant under the reflection of the height, whose translates satisfy
m(· + (j-1)t) = m(· + (j+1)t) + ρ_j dx on the line y = 0 of the strip |y| < t, for all j ≥ 1.  Then m is the string measure:
its restriction to the height kt is Σ ρ_j dx over j = |k|+1, |k|+3, …, and it has no mass at other heights.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original
open Axis

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- The set A ∩ {|y| < t}, moved to the height v. -/
def lift (t v : ℝ) (A : Set (X × ℝ)) : Set (X × ℝ) := {p | (p.1, p.2 - v) ∈ A ∧ |p.2 - v| < t}

theorem lift_meas (t v : ℝ) {A : Set (X × ℝ)} (hA : MeasurableSet A) : MeasurableSet (lift t v A) :=
  ((low_meas v) hA).inter ((isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const).measurableSet)

theorem low_strip (m : Measure (X × ℝ)) (t v : ℝ) {A : Set (X × ℝ)} (hA : MeasurableSet A) :
    (low m v).restrict (univ ×ˢ Ioo (-t) t) A = m (lift t v A) := by
  have hS : MeasurableSet (univ ×ˢ Ioo (-t) t : Set (X × ℝ)) := MeasurableSet.univ.prod measurableSet_Ioo
  rw [Measure.restrict_apply hA, low, Measure.map_apply (low_meas v) (hA.inter hS)]
  congr 1; ext p
  simp only [lift, mem_preimage, mem_inter_iff, mem_prod, mem_univ, true_and, mem_ofPred_eq, mem_Ioo, abs_lt]

/-- The part of A on the line y = 0. -/
def base (A : Set (X × ℝ)) : Set X := (fun x => (x, (0:ℝ))) ⁻¹' A

theorem base_meas {A : Set (X × ℝ)} (hA : MeasurableSet A) : MeasurableSet (base A) :=
  (by fun_prop : Measurable fun x : X => (x, (0:ℝ))) hA

/-- The string measure in the strip around the height kt, k ≥ 0. -/
theorem strM_lift {κ : Measure X} [SFinite κ] [κ.IsAddLeftInvariant] [κ.IsNegInvariant] {t : ℝ} (ht : 0 < t) (ρ : ℕ → X → ℝ)
    (k : ℕ) {A : Set (X × ℝ)} (hA : MeasurableSet A) :
    strM κ t ρ (lift t (k * t) A) = ∑' i : ℕ, (κ.withDensity fun x => ENNReal.ofReal (ρ (k + 1 + 2*i) x)) (base A) := by
  have h1 : strM κ t ρ (lift t (k * t) A) = strM κ t ρ (Prod.fst ⁻¹' base A ∩ {p | p.2 = k * t}) := by
    have e : lift t (k * t) A =ᵐ[strM κ t ρ] (Prod.fst ⁻¹' base A ∩ {p | p.2 = k * t} : Set (X × ℝ)) := by
      have h0 : ∀ᵐ p ∂strM κ t ρ, ∃ n : ℤ, p.2 = n * t := by
        have := strM_off (μ := κ) (t := t) (ρ := ρ)
        rw [ae_iff]; simpa using this
      filter_upwards [h0] with p hp
      obtain ⟨n, hn⟩ := hp
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨h2, h3⟩ := (h : (p.1, p.2 - k * t) ∈ A ∧ |p.2 - k * t| < t)
        have h4 : n = k := by
          rw [hn, ← sub_mul, abs_mul, abs_of_pos ht] at h3
          have h5 : |(n:ℝ) - k| < 1 := lt_of_mul_lt_mul_right (by rwa [one_mul]) ht.le
          have h6 : |n - (k:ℤ)| < 1 := by exact_mod_cast h5
          exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h6)
        have h7 : p.2 = k * t := by rw [hn, h4]; push_cast; rfl
        refine ⟨?_, h7⟩
        rw [h7, sub_self] at h2
        exact h2
      · obtain ⟨h2, h3⟩ := (h : p.1 ∈ base A ∧ p.2 = k * t)
        show (p.1, p.2 - k * t) ∈ A ∧ |p.2 - k * t| < t
        rw [h3, sub_self, abs_zero]
        exact ⟨h2, ht⟩
    exact measure_congr e
  have h2 := lineX_strM (μ := κ) (ρ := ρ) ht.ne' (k:ℤ)
  rw [h1, ← lineX_apply _ _ (base_meas hA)]
  push_cast at h2
  rw [h2, Measure.sum_apply _ (base_meas hA), Int.natAbs_natCast]

section
variable {κ : Measure X} {m : Measure (X × ℝ)} [IsFiniteMeasure m] {t : ℝ} {ρ : ℕ → X → ℝ}

/-- Far up there is little mass. -/
theorem lift_tail (ht : 0 < t) (k : ℕ) (A : Set (X × ℝ)) :
    Tendsto (fun n : ℕ => m (lift t ((k + 2*n : ℕ) * t) A)) atTop (𝓝 0) := by
  set S : ℕ → Set (X × ℝ) := fun n => {p | ((n:ℝ) - 1) * t ≤ p.2} with hS
  have h1 : Tendsto (fun n : ℕ => m (S n)) atTop (𝓝 (m (⋂ n : ℕ, S n))) := by
    refine tendsto_measure_iInter_atTop (fun n => (measurableSet_le measurable_const measurable_snd).nullMeasurableSet) ?_
      ⟨0, measure_ne_top _ _⟩
    intro a b hab p (hp : ((b:ℝ) - 1) * t ≤ p.2)
    have h : (a:ℝ) ≤ b := by exact_mod_cast hab
    exact (mul_le_mul_of_nonneg_right (by linarith) ht.le).trans hp
  have h2 : (⋂ n : ℕ, S n) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨n, hn⟩ := exists_nat_gt (p.2 / t + 1)
    have h3 : ((n:ℝ) - 1) * t ≤ p.2 := mem_iInter.1 hp n
    have h4 : p.2 < ((n:ℝ) - 1) * t := by rw [← div_lt_iff₀ ht]; linarith
    linarith
  rw [h2, measure_empty] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun n => measure_mono ?_
  rintro p ⟨-, hp⟩
  have h3 := (abs_lt.1 hp).1
  push_cast at h3
  show ((n:ℝ) - 1) * t ≤ p.2
  have h4 : (0:ℝ) ≤ k * t := by positivity
  have h5 : (0:ℝ) ≤ n * t := by positivity
  nlinarith

/-- 10_axisroots.tex:168-170: summing upwards in steps of two. -/
theorem lift_sum (ht : 0 < t) (H : ∀ j : ℕ, 1 ≤ j → (low m (((j:ℝ) - 1) * t)).restrict (univ ×ˢ Ioo (-t) t) =
      (low m (((j:ℝ) + 1) * t)).restrict (univ ×ˢ Ioo (-t) t) +
        (κ.withDensity fun x => ENNReal.ofReal (ρ j x)).map fun x => (x, (0:ℝ)))
    (k : ℕ) {A : Set (X × ℝ)} (hA : MeasurableSet A) :
    m (lift t (k * t) A) = ∑' i : ℕ, (κ.withDensity fun x => ENNReal.ofReal (ρ (k + 1 + 2*i) x)) (base A) := by
  set w : ℕ → ℝ≥0∞ := fun j => (κ.withDensity fun x => ENNReal.ofReal (ρ j x)) (base A) with hw
  have step : ∀ j : ℕ, m (lift t (j * t) A) = m (lift t ((j + 2 : ℕ) * t) A) + w (j + 1) := fun j => by
    have h1 := congrArg (fun γ => γ A) (H (j + 1) (by omega))
    simp only [add_apply] at h1
    rw [low_strip _ _ _ hA, low_strip _ _ _ hA, Measure.map_apply (by fun_prop) hA] at h1
    rw [show ((j + 2 : ℕ) : ℝ) * t = (((j + 1 : ℕ) : ℝ) + 1) * t by push_cast; ring,
      show (j:ℝ) * t = (((j + 1 : ℕ) : ℝ) - 1) * t by push_cast; ring, h1]
    rfl
  have many : ∀ n : ℕ, m (lift t (k * t) A) = m (lift t ((k + 2*n : ℕ) * t) A) + ∑ i ∈ Finset.range n, w (k + 1 + 2*i) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, step, Finset.sum_range_succ, show k + 2 * n + 2 = k + 2 * (n + 1) by ring,
        show k + 2 * n + 1 = k + 1 + 2 * n by ring, add_assoc, add_comm (w _)]
  have h1 : Tendsto (fun n : ℕ => m (lift t ((k + 2*n : ℕ) * t) A) + ∑ i ∈ Finset.range n, w (k + 1 + 2*i)) atTop
      (𝓝 (0 + ∑' i, w (k + 1 + 2*i))) := (lift_tail ht k A).add CompleteLattice.summable.hasSum.tendsto_sum_nat
  rw [zero_add] at h1
  exact tendsto_nhds_unique (tendsto_const_nhds.congr many) h1

/-- 10_axisroots.tex:168-175: the restrictions to the horizontal lines determine m. -/
theorem chain [SFinite κ] [κ.IsAddLeftInvariant] [κ.IsNegInvariant] (ht : 0 < t)
    (hs : m.map (fun p : X × ℝ => (p.1, -p.2)) = m)
    (H : ∀ j : ℕ, 1 ≤ j → (low m (((j:ℝ) - 1) * t)).restrict (univ ×ˢ Ioo (-t) t) =
      (low m (((j:ℝ) + 1) * t)).restrict (univ ×ˢ Ioo (-t) t) +
        (κ.withDensity fun x => ENNReal.ofReal (ρ j x)).map fun x => (x, (0:ℝ))) :
    m = strM κ t ρ := by
  have hr : Measurable fun p : X × ℝ => (p.1, -p.2) := by fun_prop
  -- on the strip around the height kt
  have key : ∀ (k : ℕ) (B : Set (X × ℝ)), MeasurableSet B → (∀ p ∈ B, |p.2 - k * t| < t) → m B = strM κ t ρ B := by
    intro k B hB hB'
    set A : Set (X × ℝ) := (fun p => (p.1, p.2 + k * t)) ⁻¹' B with hAd
    have hA : MeasurableSet A := (by fun_prop : Measurable fun p : X × ℝ => (p.1, p.2 + k * t)) hB
    have e : lift t (k * t) A = B := by
      ext p
      show ((p.1, p.2 - k * t + k * t) ∈ B ∧ |p.2 - k * t| < t) ↔ p ∈ B
      rw [sub_add_cancel]
      exact ⟨fun h => h.1, fun h => ⟨h, hB' p h⟩⟩
    rw [← e, lift_sum ht H k hA, strM_lift ht ρ k hA]
  have key' : ∀ (k : ℕ) (B : Set (X × ℝ)), MeasurableSet B → (∀ p ∈ B, |p.2 + k * t| < t) → m B = strM κ t ρ B := by
    intro k B hB hB'
    have h1 := key k ((fun p : X × ℝ => (p.1, -p.2)) ⁻¹' B) (hr hB) fun p hp => by
      have := hB' _ hp
      rw [← abs_neg]; simpa [add_comm, sub_eq_add_neg] using this
    rw [← Measure.map_apply hr hB, ← Measure.map_apply hr hB, hs, strM_symm] at h1
    exact h1
  have cover : (⋃ k : ℤ, {p : X × ℝ | |p.2 - k * t| < t}) = univ := by
    refine eq_univ_of_forall fun p => mem_iUnion.2 ⟨⌊p.2 / t⌋, ?_⟩
    have h1 := Int.floor_le (p.2 / t)
    have h2 := Int.lt_floor_add_one (p.2 / t)
    rw [le_div_iff₀ ht] at h1
    rw [div_lt_iff₀ ht] at h2
    show |p.2 - (⌊p.2 / t⌋ : ℤ) * t| < t
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  refine (Measure.ext_iff_of_iUnion_eq_univ cover).2 fun k => ?_
  have hT : MeasurableSet {p : X × ℝ | |p.2 - k * t| < t} :=
    (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const).measurableSet
  ext B hB
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact key n _ (hB.inter hT) fun p hp => by simpa using hp.2
  · exact key' n _ (hB.inter hT) fun p hp => by simpa using hp.2

end

#print axioms strM_lift
#print axioms lift_sum
#print axioms chain

end XXZ.AnnalsGibbs.TBA.Original
