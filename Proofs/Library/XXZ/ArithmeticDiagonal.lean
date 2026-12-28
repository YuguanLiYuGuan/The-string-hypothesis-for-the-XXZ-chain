import XXZ.ArithmeticHeavy
import XXZ.ArithmeticMeasure
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Filter Polynomial
open scoped Topology ENNReal
noncomputable section
namespace XXZ.Arithmetic
variable {P : ℕ → ℤ[X]} {μ : ProbabilityMeasure ℂ}

def diag (S : Set ℂ) : Set (ℂ × ℂ) := {p | p.1 = p.2 ∧ 2*p.1 ∈ S}

theorem diag_closed {S : Set ℂ} (hS : IsClosed S) : IsClosed (diag S) :=
  (isClosed_eq continuous_fst continuous_snd).inter
    (hS.preimage (continuous_const.mul continuous_fst))

private theorem rootSum_point (s : Multiset ℂ) (z : ℂ) :
    rootSum s {z} = (s.count (2 * z) : ℝ≥0∞) := by
  induction s using Multiset.induction_on with
  | empty => simp [rootSum]
  | cons w s ih =>
    rw [show rootSum (w ::ₘ s) = Measure.dirac (w / 2) + rootSum s by simp [rootSum],
      add_apply, Measure.dirac_apply' _ (measurableSet_singleton _), ih,
      Multiset.count_cons]
    by_cases h : 2 * z = w
    · subst w
      simp [add_comm]
    · have hu : w / 2 ∉ ({z} : Set ℂ) := by
        intro e
        change w / 2 = z at e
        apply h
        rw [← e, mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)]
      rw [Set.indicator_of_notMem hu, ite_eq_right h]
      simp

theorem rootLaw_point (p : ℤ[X]) (hp : 0 < p.natDegree) (z : ℂ) :
    (rootLaw p hp : Measure ℂ).real {z} =
      ((polyC p).rootMultiplicity (2 * z) : ℝ) / p.natDegree := by
  rw [Measure.real_def]
  change (((p.natDegree : ℝ≥0∞)⁻¹ • rootSum (polyC p).roots : Measure ℂ) {z}).toReal = _
  rw [smul_apply, rootSum_point, count_roots, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_mul_inv, mul_comm]

private theorem diagonal_bound (ν : Measure ℂ) [IsProbabilityMeasure ν] {S : Set ℂ}
    (hS : S.Finite) {ε : ℝ} (he : 0 < ε) (h : ∀ z : ℂ, 2*z ∉ S → ν.real {z} ≤ ε) :
    (ν.prod ν).real (diag Set.univ) ≤ (ν.prod ν).real (diag S) + ε := by
  have hs : diag Set.univ ⊆ diag S ∪ diag Sᶜ := by
    intro p hp
    by_cases hz : 2*p.1 ∈ S
    · exact Or.inl ⟨hp.1,hz⟩
    exact Or.inr ⟨hp.1,hz⟩
  refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans ?_)
  apply add_le_add_right
  have hm : MeasurableSet (diag Sᶜ) :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet.inter
      (hS.measurableSet.compl.preimage (continuous_const.mul continuous_fst).measurable)
  have h1 : (ν.prod ν) (diag Sᶜ) ≤ ENNReal.ofReal ε := by
    rw [Measure.prod_apply hm]
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal ε) ?_).trans (by simp)
    intro z
    change ν (Prod.mk z ⁻¹' diag Sᶜ) ≤ ENNReal.ofReal ε
    by_cases hz : 2*z ∈ S
    · have hempty : Prod.mk z ⁻¹' diag Sᶜ = ∅ := by ext; simp [diag,hz]
      rw [hempty,measure_empty]
      exact bot_le
    · have hsub : Prod.mk z ⁻¹' diag Sᶜ ⊆ {z} := fun y hy => hy.1.symm
      refine (measure_mono hsub).trans ?_
      rw [← ENNReal.toReal_le_toReal (measure_ne_top ν _) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal he.le]
      exact h z hz
  rw [Measure.real_def, ← ENNReal.toReal_ofReal he.le]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h1

/-- All but ε of the diagonal mass eventually comes from a fixed finite
set of roots independent of n. The set S uses X coordinates, not Δ. -/
theorem RootLimit.heavy (d : RootLimit P μ) (hr : ∀ n, NoRealRoots (P n))
    {ε : ℝ} (he : 0 < ε) :
    ∃ S : Set ℂ, S.Finite ∧ (∀ z ∈ S, integralNonreal z) ∧
    ∀ᶠ n in atTop, let ν := (rootLaw (P n) (d.positive n) : Measure ℂ)
                   (ν.prod ν).real (diag Set.univ) ≤ (ν.prod ν).real (diag S) + ε := by
  obtain ⟨R, _, hR⟩ := d.radiusBound
  obtain ⟨S,hS,hsi,hs⟩ := finite_heavy_roots (R*2) ε he
  refine ⟨S, hS, hsi, ?_⟩
  filter_upwards [d.small.eventually_lt_const
    (mul_pos he (Real.log_pos (by norm_num : (1 : ℝ) < 2)))] with n hn
  have hpn := d.positive n
  have hd : (0 : ℝ) < (P n).natDegree := by exact_mod_cast hpn
  have hp : P n ≠ 0 := by
    intro e
    simp [e] at hpn
  have hb : ∀ w ∈ (polyC (P n)).roots, ‖w‖ ≤ R*2 := by
    intro w hw
    have hz := hR n w hw
    rwa [norm_div, Complex.norm_two, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at hz
  have ht : Real.log ‖(polyC (P n)).leadingCoeff‖ < ε * (P n).natDegree * Real.log 2 := by
    rw [rate, div_lt_iff₀ hd] at hn
    simpa only [mul_right_comm ε] using hn
  refine diagonal_bound _ hS he ?_
  intro z hz
  rw [rootLaw_point, div_le_iff₀ hd]
  by_contra! h
  have hm : 0 < (polyC (P n)).rootMultiplicity (2*z) := by
    exact_mod_cast (mul_pos he hd).trans h
  have hz' : 2*z ∈ (polyC (P n)).roots :=
    (mem_roots (polyC_ne_zero hp)).mpr ((rootMultiplicity_pos (polyC_ne_zero hp)).mp hm)
  exact hz (hs (P n) hp hb (hr n) ht _ hz' h.le)

end XXZ.Arithmetic

